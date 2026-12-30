#[test]
fn support_masks_shift_binders_and_keep_the_complete_suffix() {
    let environment = Environment::new();
    let mut en = engine(&environment);
    let sort = en.t.node(Node::Sort(0));
    let outer = en.t.node(Node::Bound(130));
    let first = en.t.node(Node::Bound(1));
    let middle = en.t.node(Node::Bound(64));
    let bound = en.t.node(Node::Bound(0));
    let body = en.t.node(Node::App(first, outer));
    let body = en.t.node(Node::App(bound, body));
    let body = en.t.node(Node::lam(sort, body));
    let term = en.t.node(Node::let_(sort, middle, body));
    en.t.freeze();
    let one = en.nat(BigUint::one());
    let x = en.fresh(0, one);
    let y = en.fresh(1, one);
    let base = (0..129).fold(ROOT, |env, _| en.extend(env, one));
    let a = en.extend(base, x);
    let b = en.extend(base, y);
    en.s.wide = Some(WideReads::new(&mut en.s.support));
    // The distant variable can contribute an unknown high bit at
    // both binders, even though neither position is actually read.
    assert_eq!(en.read_word(term), Ok(Some(3 << 62)));
    assert_eq!(en.read_word(body), Ok(Some((1 << 63) | 1)));
    let key = en.wide_key(a, term).unwrap();
    assert_ne!(key, a);
    assert_eq!(en.wide_key(b, term), Ok(key));
    assert_eq!(en.view().lookup(key, 0), Err(LookupErr::OutsidePruned));
    for i in 1..130 {
        assert_eq!(en.view().lookup(key, i), Ok(one));
    }
    let pushed = en.extend(key, y);
    let projected = en.wide_key(pushed, term).unwrap();
    assert_ne!(projected, pushed);
    for i in 0..2 {
        assert_eq!(en.view().lookup(projected, i), Err(LookupErr::OutsidePruned));
    }
    for i in 2..131 {
        assert_eq!(en.view().lookup(projected, i), Ok(one));
    }
    // A bit in the leading run and all suffix cells are retained literally.
    let used = en.wide_key(a, body).unwrap();
    assert_eq!(en.view().lookup(used, 0), Ok(x));
    assert_ne!(en.wide_key(b, body).unwrap(), used);
    let changed = en.extend(ROOT, y);
    let changed = (0..128).fold(changed, |env, _| en.extend(env, one));
    let changed = en.extend(changed, x);
    let other = en.wide_key(changed, term).unwrap();
    assert_ne!(other, key);
    assert_eq!(en.view().lookup(other, 129), Ok(y));
}

#[test]
fn wide_support_is_charged_through_retry_and_dropped_at_the_job_boundary() {
    let environment = Environment::new();
    let mut en = engine(&environment);
    let var = en.t.node(Node::Bound(128));
    let e = en.t.node(Node::App(var, var));
    en.t.freeze();
    let live = en.s.live_size();
    let cap = en.s.size();
    en.s.wide = Some(WideReads::new(&mut en.s.support));
    assert_eq!(en.read_word(e), Ok(Some(0)));
    let peak = en.s.support.peak;
    assert!(peak > en.s.support.live);
    assert_eq!(en.s.live_size(), live + en.s.support.live);
    assert_eq!(en.s.size(), cap + peak);
    let (t, store) = en.into_native_retry();
    let mut retry = Engine::new(
        crate::limits::Config::DEFAULT,
        t,
        None,
        &environment,
        &crate::synthetic::Context::LIVE,
        store,
        vec![],
        false,
        false,
    );
    retry.enable_wide_inference();
    assert_eq!(retry.wide_remaining, 0);
    retry.start_attempt(crate::limits::Budget::fixed(1));
    assert_eq!(retry.region_at, usize::MAX);
    assert_eq!(retry.s.wide.as_ref().unwrap().get(e), Some(0));
    let (_, mut store) = retry.into_parts();
    assert!(store.wide.is_none());
    assert_eq!(store.live_size(), live);
    assert_eq!(store.finish_job_size(), cap + peak);
    assert_eq!(store.size(), cap);
}

#[test]
fn clearing_and_changing_generation_drop_sparse_prefixes() {
    use crate::synthetic::{Context, SPELLINGS};
    let ctx1 = Context::new(1, [None; SPELLINGS.len()], None);
    let ctx2 = Context::new(2, [None; SPELLINGS.len()], None);
    for mode in 0..4 {
        let mut store = Store::default().for_context(&ctx1);
        store.wide = Some(WideReads::new(&mut store.support));
        match mode {
            0 => store.clear(),
            1 => store.release_values(),
            2 => store.reset_keeping_verdicts(),
            _ => store = store.for_context(&ctx2),
        }
        assert!(store.wide.is_none());
        assert_eq!((store.support.live, store.support.peak), (0, 0));
    }
}

#[test]
fn wide_keys_require_stable_terms_exact_scope_and_a_live_inference() {
    let environment = Environment::new();
    for case in ["hit", "deferred", "changed", "rewound", "miss", "scope", "trial", "region", "probe"] {
        let mut en = engine(&environment);
        let x = en.t.node(Node::Bound(1024));
        let term = en.t.node(Node::App(x, x));
        if case != "rewound" {
            en.t.freeze();
        }
        let one = en.nat(BigUint::one());
        let two = en.nat(BigUint::from(2u32));
        let first = en.fresh(0, one);
        let second = en.fresh(1, one);
        let mut old = en.extend(ROOT, one);
        let mut new = en.extend(ROOT, if case == "changed" { two } else { one });
        for _ in 1..1024 {
            old = en.extend(old, one);
            new = en.extend(new, one);
        }
        let old = en.extend(old, first);
        let new = en.extend(new, second);
        let key = en.wide_key(old, term).unwrap();
        let scope = en.scope;
        if case != "miss" {
            en.insert_infer(pack(key.0, term), (one, if case == "scope" { 0 } else { scope }));
        }
        en.wide_remaining = 0;
        match case {
            "deferred" => en.wide_remaining = 1026,
            "trial" => en.first_trial_env = en.s.envs.len() as u32,
            "region" => en.open_region(),
            "probe" => en.probe = Some(PROBE_BUDGET),
            _ => {}
        }
        en.depth_limit = 0;
        let p = en.view().packed(term);
        assert_eq!(
            en.infer_wide(new, term, p, scope),
            if case == "hit" { Ok(one) } else { Err(Fail) },
            "{case}"
        );
    }
}

#[test]
fn wide_suffix_declines_detached_dense_frames_and_obeys_frame_limits() {
    let environment = Environment::new();
    let mut en = engine(&environment);
    let far = en.t.node(Node::Bound(128));
    let term = en.t.node(Node::App(far, far));
    en.t.freeze();
    let one = en.nat(BigUint::one());
    let x = en.fresh(0, one);
    let base = (0..128).fold(ROOT, |env, _| en.extend(env, one));
    let mut detached = en.s.envs[base.0 as usize];
    assert!(detached.is_dense());
    let id = env_id(en.s.envs.len());
    detached.parent = ROOT;
    detached.value = UNUSED;
    en.s.envs.push(detached);
    let unindexed = en.extend(id, x);
    assert_eq!(en.wide_key(unindexed, term), Ok(unindexed));
    let indexed = en.extend(base, x);
    en.budget.frame_limit = en.s.frame_values.len();
    assert_eq!(en.wide_key(indexed, term), Err(Fail));
    assert_frame_refusal(&mut en);
}

#[test]
fn wide_unused_capture_in_a_beta_redex() {
    let environment = Environment::new();
    for (warm, paired) in [(false, false), (true, false), (false, true), (true, true)] {
        let mut en = engine(&environment);
        en.enable_wide_inference();
        en.wide_remaining = 0;
        let one = en.t.succ(0);
        let prop = en.t.node(Node::Sort(0));
        let ty = en.t.node(Node::Sort(one));
        let expected = en.t.node(Node::pi(prop, ty));
        // In the lambda environment, slots 1..=65 are read. Slot 0
        // belongs to the beta binder and never occurs in the body.
        // With one read per domain the high carry reaches slot 0
        // and conservatively keeps it. Pairing reads leaves a real hole.
        let stride = if paired { 2 } else { 1 };
        let mut tail = prop;
        for j in (0..65).step_by(stride).rev() {
            let index = (j + j / stride + 2) as u32;
            let mut domain = en.t.node(Node::Bound(index));
            if paired && j < 64 {
                let next = en.t.node(Node::Bound(index + 2));
                domain = en.t.node(Node::let_(ty, domain, next));
            }
            tail = en.t.node(Node::pi(domain, tail));
        }
        let lam = en.t.node(Node::lam(prop, tail));
        let head = en.t.node(Node::lam(ty, lam));
        let redex = en.t.node(Node::App(head, prop));
        en.t.freeze();
        let pv = en.eval(ROOT, prop).unwrap();
        let tv = en.eval(ROOT, ty).unwrap();
        let env = (0..1024).fold(ROOT, |env, _| en.extend(env, pv));
        let closed = en.extend(env, pv);
        let x = en.fresh(0, tv);
        let open = en.extend(env, x);
        assert_eq!(en.fast_key_env(closed, lam), Ok(closed));
        assert_eq!(en.fast_key_env(open, lam), Ok(open));
        let prev = if warm { closed } else { open };
        en.d = 1;
        let first = en.infer(true, prev, lam).unwrap();
        assert_eq!(en.closed(first), warm || paired);
        assert!(
            en.lookup_infer(pack((if warm { open } else { closed }).0, lam))
                .is_none()
        );
        let again = en.infer(true, if warm { open } else { closed }, lam).unwrap();
        assert_ne!(first, again);
        assert_eq!(en.closed(again), !warm || paired);
        let with_open = if warm { again } else { first };
        let Val::LamType(_, captured, _) = en.view().val(with_open) else { panic!() };
        let slot = if paired { Err(LookupErr::OutsidePruned) } else { Ok(x) };
        assert_eq!(en.view().lookup(captured, 0), slot);
        en.d = 0;
        let result = en.infer(true, env, redex).unwrap();
        assert_eq!(result, if warm == paired { again } else { first });
        assert!(en.closed(result));
        assert_eq!(en.quote(result), Ok(expected));
        let reference = en.eval(ROOT, expected).unwrap();
        assert_eq!(en.conv_types(result, reference), Ok(true));

        // Bypass the root memo and infer under the new capture directly.
        en.d = 1;
        let packed = en.view().packed(lam);
        let fresh = en
            .infer_compound(true, if warm { open } else { closed }, lam, packed)
            .unwrap();
        assert_ne!(again, fresh);
        assert_ne!(en.closed(fresh), warm);
        assert_eq!(en.conv_types(again, fresh), Ok(true));
        assert_eq!(en.quote(fresh), Ok(expected));
    }
}

#[test]
fn wide_let_bindings_keep_the_ordinary_depth_threshold() {
    static RUN: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
    for subterm in [false, true] {
        for wrappers in [15, 16] {
            // The unused innermost binding is a let, not a rigid variable.
            let mut t = Terms::new();
            let one = t.succ(0);
            let prop = t.node(Node::Sort(0));
            let ty = t.node(Node::Sort(one));
            let other = t.node(Node::pi(prop, prop));
            let far = t.node(Node::Bound(129));
            let child = t.node(Node::let_(ty, prop, far));
            let inner = t.node(Node::let_(ty, child, far));
            let zero = t.node(Node::Bound(0));
            let warm = t.node(Node::let_(ty, inner, prop));
            let last = if subterm { child } else { inner };
            let deep = (0..wrappers).fold(last, |v, _| t.node(Node::let_(ty, v, zero)));
            let mut bind = |first, last, body| {
                let body = t.node(Node::let_(ty, last, body));
                let body = (0..127).fold(body, |v, _| t.node(Node::let_(ty, prop, v)));
                t.node(Node::let_(ty, first, body))
            };
            let a = bind(prop, other, inner);
            let b = bind(prop, prop, warm);
            let c = bind(other, prop, inner);
            let deep_b = bind(prop, prop, deep);
            let mut root = deep_b;
            for x in [c, b, a] {
                root = t.node(Node::pi(x, root));
            }
            let limits = crate::limits::with_limits(10000, 9, &RUN, crate::limits::Limits::declaring);
            let (store, result) = check_retry_axiom(t, root, limits);
            assert_eq!(store.discarded_peak > 0, wrappers == 16, "subterm={subterm}, wrappers={wrappers}");
            assert!(!store.speculative);
            assert_eq!(store.support.peak, 0);
            if wrappers == 15 {
                result.unwrap();
            } else {
                let error = result.unwrap_err();
                assert!(matches!(error.exception(), KernelException::DeepRecursion));
                assert_eq!(error.to_string(), "recursion depth limit exceeded");
            }
        }
    }
}

#[test]
fn wide_frame_index_requires_exact_substitution_and_retained_values() {
    let environment = Environment::new();
    let mut en = engine(&environment);
    let far = en.t.node(Node::Bound(128));
    let term = en.t.node(Node::App(far, far));
    en.t.freeze();
    let one = en.nat(BigUint::one());
    let two = en.nat(BigUint::from(2u32));
    let x = en.fresh(0, one);
    let base = (0..128).fold(ROOT, |env, _| en.extend(env, one));
    let env = en.extend(base, x);
    let key = en.wide_key(env, term).unwrap();
    assert_ne!(key, env);
    // Simulate a collision by changing the candidate under the original route.
    let index = key.0 as usize;
    let frame = en.s.envs[index];
    en.s.envs[index].subst ^= 1;
    assert_eq!(en.wide_key(env, term), Ok(env));
    en.s.envs[index] = frame;
    let last = frame.frame_start() as usize + frame.presence.count_ones() as usize - 1;
    en.s.frame_values[last] = two;
    assert_eq!(en.wide_key(env, term), Ok(env));
    en.s.frame_values[last] = one;
    assert_eq!(en.wide_key(env, term), Ok(key));
}

#[test]
fn the_binder_carry_covers_index_64_without_shifting_its_domain() {
    let environment = Environment::new();
    let mut en = engine(&environment);
    let far = en.t.node(Node::Bound(64));
    let domain = en.t.node(Node::Bound(3));
    let value = en.t.node(Node::Bound(8));
    let body = en.t.node(Node::App(far, domain));
    let lam = en.t.node(Node::lam(domain, body));
    let pi = en.t.node(Node::pi(domain, body));
    let term = en.t.node(Node::let_(domain, value, body));
    en.t.freeze();
    en.s.wide = Some(WideReads::new(&mut en.s.support));
    let common = (1 << 63) | (1 << 3) | (1 << 2);
    assert_eq!(en.read_word(lam), Ok(Some(common)));
    assert_eq!(en.read_word(pi), Ok(Some(common)));
    assert_eq!(en.read_word(term), Ok(Some(common | (1 << 8))));
    assert_eq!(en.read_word(body), Ok(Some(1 << 3)));
}

#[test]
fn a_declined_wide_key_also_marks_an_ordinary_error_for_retry() {
    let mut environment = Environment::new();
    let name = environment.name("retry");
    let mut en = engine(&environment);
    let prop = en.t.node(Node::Sort(0));
    let far = en.t.node(Node::Bound(129));
    let term = en.t.node(Node::let_(prop, prop, far));
    let bad = en.t.node(Node::let_(prop, prop, prop));
    en.t.freeze();
    en.enable_wide_inference();
    let pv = en.eval(ROOT, prop).unwrap();
    let env = (0..129).fold(ROOT, |env, _| en.extend(env, pv));
    en.wide_remaining = 258;
    assert!(!en.project_wide(env));
    assert_eq!(en.wide_remaining, 129);
    assert!(!en.s.speculative);
    assert!(en.project_wide(env));
    assert_eq!(en.wide_key(env, term), Ok(env));
    let (mut t, mut store) = en.into_parts();
    assert!(store.speculative);
    store.clear();
    let context = crate::synthetic::Context::new(0, [None; crate::synthetic::SPELLINGS.len()], None);
    let d = Decl {
        name, params: vec![], ty: bad, kind: Kind::Axiom, unsafe_: false, partial: false, identity: None,
    };
    let (fork, lease) = t.fork_leased();
    let (_, store, result) = crate::check::check_declaration(
        fork, &environment, &context, store, &d, None, false, crate::limits::Limits::none(),
    );
    t.retire(lease);
    assert!(store.discarded_peak > 0);
    assert!(!store.speculative);
    assert!(result.unwrap_err().to_string().contains("let value type mismatch"));
}
