mod tests {
    use super::*;
    use crate::limits::{Budget, Limits, with_limits};

    // Check the allocation model whenever the toolchain or hashbrown changes.
    // The global entry budget is shared across leaves, none larger than 512.
    #[test]
    fn support_charges_cover_growth_and_replacement() {
        let block = Vec::<Step>::with_capacity(BLOCK);
        assert_eq!(block.capacity(), BLOCK);
        let links = 2 * size_of::<usize>();
        assert_eq!(Pending::bytes(), size_of_val(&block) + links + BLOCK * size_of::<Step>());
        let per_key = (1..=512).map(|n| bytes(n).div_ceil(n)).max().unwrap();
        let split = size_of::<[Words; 16]>() + 512 * per_key + bytes(512);
        assert!(ADMIT + split <= 512 << 20);
        assert!(ADMIT + Pending::bytes() <= 512 << 20);
        for replace in [false, true] {
            let mut map = FxHashMap::default();
            let mut usage = Usage::default();
            for key in 0..512 {
                put(&mut map, key, key, &mut usage);
                if replace {
                    put(&mut map, key, !key, &mut usage);
                }
                let cap = map.capacity();
                let buckets = (cap + cap / 7).next_power_of_two();
                assert_eq!(cap, buckets - (buckets / 8).max(1));
                assert_eq!(usage.live, bytes(map.len()));
                assert!(usage.live >= buckets * (size_of::<(u64, u64)>() + 1) + 16);
            }
        }
    }

    #[test]
    fn frame_and_mask_routes_are_separate_and_charged() {
        let mut usage = Usage::default();
        let mut wide = WideReads::new(&mut usage);
        let empty = usage.live;
        let mut budget = Budget::unlimited();
        assert!(wide.insert(2, u64::MAX, &mut usage, &mut budget).unwrap());
        assert_eq!(wide.frame(EnvId(2), 4), None);
        let words = usage.live - empty;
        assert!(wide.remember_frame(EnvId(2), 4, EnvId(3), &mut usage, &mut budget).unwrap());
        assert_eq!(wide.frame(EnvId(2), 4), Some(EnvId(3)));
        assert_eq!(wide.frame(EnvId(1), 4), None);
        assert_eq!(wide.get(2), Some(u64::MAX));
        assert_eq!(usage.live, empty + 2 * words);
        assert_eq!(usage.live, usage.peak);
    }

    #[test]
    fn skewed_growth_can_stop_before_splitting_without_losing_words() {
        let mut usage = Usage::default();
        let mut wide = WideReads::new(&mut usage);
        // Invert the route to force the first 13 nibbles to coincide.
        let mut inverse = 1u64;
        for _ in 0..6 {
            inverse = inverse.wrapping_mul(2u64.wrapping_sub(route(inverse)));
        }
        assert_eq!(route(inverse), 1);
        let key = |n: u64| n.wrapping_mul(inverse);
        let mut budget = Budget::unlimited();
        let insert = |w: &mut WideReads, n: u64, usage: &mut Usage, budget: &mut Budget| {
            w.words.insert(key(n), !n, &mut w.steps, &mut w.entries, usage, budget)
        };
        for n in 0..512 {
            insert(&mut wide, n, &mut usage, &mut budget).unwrap();
        }
        static STOP: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);
        let mut stopped = Budget::from(with_limits(0, 0, &STOP, Limits::declaring));
        let before = usage.live;
        assert!(insert(&mut wide, 512, &mut usage, &mut stopped).is_err());
        assert_eq!(usage.live, before);
        assert!(stopped.spent());
        assert_eq!(wide.words.get(key(512)), None);
        for n in 512..4096 {
            insert(&mut wide, n, &mut usage, &mut budget).unwrap();
        }
        for n in 0..4096 {
            assert_eq!(wide.words.get(key(n)), Some(!n));
        }
        fn allocated(node: &Words) -> usize {
            match node {
                Words::Branch(children) => {
                    size_of::<[Words; 16]>() + children.iter().map(allocated).sum::<usize>()
                }
                Words::Leaf(m) => bytes(m.len()),
            }
        }
        assert_eq!(usage.live, size_of::<WideReads>() + allocated(&wide.words));
        assert!(usage.peak >= usage.live);
    }

    #[test]
    fn interrupted_stack_releases_all_remaining_blocks() {
        let mut usage = Usage::default();
        let mut stack = Pending::default();
        for n in 0..1000 {
            stack.push(Step::Visit(n), &mut usage);
        }
        for n in (100..1000).rev() {
            assert_eq!(stack.pop(&mut usage), Some(Step::Visit(n)));
        }
        assert!(usage.live > 0 && usage.peak > usage.live);
        stack.release(&mut usage);
        assert_eq!(usage.live, 0);
    }

    #[test]
    fn soft_limits_keep_completed_entries_and_propagate_real_limits() {
        let mut usage = Usage::default();
        let mut wide = WideReads::new(&mut usage);
        let mut budget = Budget::fixed(1);
        for _ in 0..64 {
            assert!(wide.step(&usage, &mut budget).unwrap());
        }
        assert!(budget.beat().is_ok());
        assert!(budget.spent());
        let mut budget = Budget::unlimited();
        assert!(wide.insert(9, 5, &mut usage, &mut budget).unwrap());
        wide.entries = ENTRIES;
        assert!(!wide.step(&usage, &mut budget).unwrap());
        assert!(!wide.insert(10, 7, &mut usage, &mut budget).unwrap());
        assert_eq!(wide.get(10), None);
        wide.entries = 1;
        let live = usage.live;
        usage.live = ADMIT;
        assert!(!wide.step(&usage, &mut budget).unwrap());
        assert!(!wide.remember_frame(EnvId(9), 4, EnvId(1), &mut usage, &mut budget).unwrap());
        assert_eq!(wide.frame(EnvId(9), 4), None);
        usage.live = live;
        wide.steps = STEPS - 1;
        assert!(wide.step(&usage, &mut budget).unwrap());
        assert!(!wide.step(&usage, &mut budget).unwrap());
        assert_eq!(wide.get(9), Some(5));
        assert!(!budget.spent());
        static STOP: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);
        let mut stopped = Budget::from(with_limits(0, 0, &STOP, Limits::declaring));
        assert!(wide.step(&usage, &mut stopped).is_err());
        assert!(stopped.spent());
    }

    #[test]
    fn identity_key_spends_one_step_without_polling() {
        use crate::env::Environment;
        use crate::nbe::{Engine, Store, ROOT};
        use crate::term::{Node, Terms};
        static STOP: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);
        let environment = Environment::new();
        let mut t = Terms::new();
        let prop = t.node(Node::Sort(0));
        let far = t.node(Node::Bound(128));
        let e = t.node(Node::App(far, far));
        t.freeze();
        let mut en = Engine::new(
            crate::limits::Config::DEFAULT, t, None, &environment,
            &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false,
        );
        en.enable_wide_inference();
        let v = en.eval(ROOT, prop).unwrap();
        let x = en.fresh(0, v);
        let env = (0..128).fold(ROOT, |env, _| en.extend(env, v));
        let env = en.extend(env, x);
        let frame = en.wide_key(env, e).unwrap();
        assert_ne!(frame, env);
        en.s.wide.as_mut().unwrap().steps = STEPS - 1;
        en.start_attempt(Budget::from(with_limits(0, 0, &STOP, Limits::declaring)));
        assert_eq!(en.fast_key_env(frame, e), Ok(frame));
        assert_eq!(en.s.wide.as_ref().unwrap().steps, STEPS);
        assert_ne!(en.fast_key_env(frame, e).unwrap(), frame);
        assert!(!en.budget.spent());
        assert!(en.wide_step().is_err());
        assert!(en.budget.spent());
    }

    #[test]
    fn exhausted_scan_allowance_falls_through_to_guarded_inference() {
        use crate::env::Environment;
        use crate::nbe::{Engine, Store, ROOT};
        use crate::term::{Node, Terms};
        let environment = Environment::new();
        let mut t = Terms::new();
        let one = t.succ(0);
        let prop = t.node(Node::Sort(0));
        let ty = t.node(Node::Sort(one));
        let far = t.node(Node::Bound(129));
        let term = t.node(Node::let_(ty, prop, far));
        t.freeze();
        let mut en = Engine::new(
            crate::limits::Config::DEFAULT,
            t,
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        );
        en.enable_wide_inference();
        en.wide_remaining = 0;
        let pv = en.eval(ROOT, prop).unwrap();
        let tv = en.eval(ROOT, ty).unwrap();
        let env = (0..1024).fold(ROOT, |env, _| en.extend(env, pv));
        let a = en.extend(env, tv);
        let x = en.fresh(0, tv);
        let b = en.extend(env, x);
        en.d = 1;
        assert_eq!(en.infer(true, a, term), Ok(tv));
        assert!(en.s.speculative);
        assert_eq!(en.s.wide.as_ref().unwrap().steps, 1);
        en.s.wide.as_mut().unwrap().steps = STEPS - 2;
        assert_eq!(en.infer(true, b, term), Ok(tv));
        let wide = en.s.wide.as_ref().unwrap();
        assert_eq!(wide.steps, STEPS);
        assert_eq!(wide.get(term), None);
        assert!(en.lookup_infer(pack(b.0, term)).is_some());
        let (_, store) = en.into_native_retry();
        assert_eq!(store.wide.unwrap().steps, STEPS);
    }
}
