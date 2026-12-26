//! The times of a module's proofs in the last build, and which of them the next one runs in children
//! (`crate::elab::lean_meta::proof_child`). A build without recorded times runs every proof in place.
use rustc_hash::FxHashSet;
use std::path::Path;

/// Seconds the module's process spends on a fork and on taking its result.
const FORK: f64 = 0.012;
/// Seconds a child spends besides its proof.
const START: f64 = 0.05;
/// A child's time for a proof over the time in place: its caches are the module's, but its writes copy pages.
const CHILD: f64 = 1.07;
/// A child has to end the module this many seconds sooner.
const GAIN: f64 = 0.01;
/// Shorter proofs count towards the time outside proofs.
const SHORT: f64 = 0.005;
/// The proofs considered for children, longest first.
const CANDIDATES: usize = 32;

/// A module's time in seconds, and the proofs in it that are not short, in source order.
#[derive(Default, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
pub(crate) struct ProofTimes {
    pub(crate) whole: f64,
    pub(crate) proofs: Vec<Proof>,
}

#[derive(Debug, PartialEq, serde::Serialize, serde::Deserialize)]
pub(crate) struct Proof {
    pub(crate) name: String,
    pub(crate) seconds: f64,
    /// The module had to run it, or lint it, again after a child had. It gets no child any more.
    pub(crate) stays: bool,
}

impl ProofTimes {
    /// The times the last build of `module` left in `dir`. What cannot be read is as good as none.
    pub(crate) fn read(dir: &Path, module: &str) -> Option<Self> {
        bincode::deserialize(&std::fs::read(dir.join(module)).ok()?).ok()
    }

    /// Leave the times for the next build, which does without them when they cannot be written.
    pub(crate) fn write(mut self, dir: &Path, module: &str) {
        self.proofs.retain(|p| p.seconds >= SHORT);
        let to = dir.join(module);
        if !self.proofs.iter().any(|p| p.seconds > 2.0 * FORK) {
            let _ = std::fs::remove_file(to);
            return;
        }
        let part = to.with_file_name(format!(".{module}.{}", std::process::id()));
        let bytes = bincode::serialize(&self).expect("times serialize");
        let _ = std::fs::create_dir_all(dir)
            .and_then(|()| std::fs::write(&part, bytes)).and_then(|()| std::fs::rename(&part, &to));
    }

    /// When the module ends with the proofs at `chosen` in children, at most `width` at once. The time outside proofs is
    /// spread evenly over the module.
    fn end(&self, chosen: &[bool], width: usize) -> f64 {
        let outside = (self.whole - self.proofs.iter().map(|p| p.seconds).sum::<f64>()).max(0.0);
        let step = outside / (self.proofs.len() + 1) as f64;
        let (mut now, mut last, mut running) = (0.0f64, 0.0f64, Vec::with_capacity(width));
        for (time, &child) in self.proofs.iter().map(|p| p.seconds).zip(chosen) {
            now += step;
            running.retain(|&end| end > now);
            if child && running.len() < width {
                now += FORK;
                let end = now + START + time * CHILD;
                running.push(end);
                last = last.max(end);
            } else {
                now += time;
            }
        }
        last.max(now + step)
    }

    /// The proofs to run in children, at most `width` at once: each in turn that brings the module's end forward most.
    pub(crate) fn choose(&self, width: usize) -> FxHashSet<String> {
        let mut candidates: Vec<usize> = (0..self.proofs.len())
            .filter(|&i| self.proofs[i].seconds > 2.0 * FORK && !self.proofs[i].stays).collect();
        candidates.sort_by(|&a, &b| self.proofs[b].seconds.total_cmp(&self.proofs[a].seconds));
        candidates.truncate(CANDIDATES);
        let mut chosen = vec![false; self.proofs.len()];
        let mut best = self.whole;
        loop {
            let next = candidates.iter().filter_map(|&i| {
                if std::mem::replace(&mut chosen[i], true) { return None; }
                let end = self.end(&chosen, width);
                chosen[i] = false;
                Some((end, i))
            }).min_by(|a, b| a.0.total_cmp(&b.0));
            match next {
                Some((end, i)) if width > 0 && end < best - GAIN => { best = end; chosen[i] = true; }
                _ => break,
            }
        }
        self.proofs.iter().zip(chosen).filter(|(_, c)| *c).map(|(p, _)| p.name.clone()).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::{Proof, ProofTimes};

    fn times(whole: f64, proofs: &[(&str, f64)]) -> ProofTimes {
        ProofTimes { whole, proofs: proofs.iter().map(|&(n, seconds)| Proof { name: n.to_owned(), seconds, stays: false }).collect() }
    }

    fn chosen(t: &ProofTimes, width: usize) -> Vec<String> {
        let mut c: Vec<_> = t.choose(width).into_iter().collect();
        c.sort();
        c
    }

    #[test]
    fn small_proofs_leave_the_children_to_the_longest() {
        let t = times(4.2, &[("a", 0.1), ("b", 0.1), ("long", 2.0), ("c", 1.8)]);
        assert!(chosen(&t, 1).contains(&"long".to_owned()));
        assert!(chosen(&t, 2).contains(&"long".to_owned()));
    }

    #[test]
    fn a_last_proof_and_an_unfit_width_give_no_children() {
        assert!(chosen(&times(1.0, &[("last", 0.9)]), 2).is_empty());
        assert!(chosen(&times(2.0, &[("a", 1.0), ("b", 0.9)]), 0).is_empty());
        assert!(chosen(&times(1.0, &[("a", 0.02), ("b", 0.02)]), 2).is_empty());
        let mut t = times(2.0, &[("a", 1.0), ("b", 0.9)]);
        assert_eq!(chosen(&t, 1), ["a"]);
        t.proofs[0].stays = true;
        assert!(chosen(&t, 1).is_empty());
    }

    #[test]
    fn times_survive_a_file_and_damage_reads_as_none() {
        let dir = std::env::temp_dir().join(format!("leap-proof-times-{}", std::process::id()));
        let t = times(1.0, &[("a", 0.5), ("short", 0.001)]);
        t.write(&dir, "M.N");
        assert_eq!(ProofTimes::read(&dir, "M.N"), Some(times(1.0, &[("a", 0.5)])));
        std::fs::write(dir.join("M.N"), [1, 2, 3]).unwrap();
        assert_eq!(ProofTimes::read(&dir, "M.N"), None);
        times(0.1, &[("a", 0.01)]).write(&dir, "M.N");
        assert!(!dir.join("M.N").exists());
        std::fs::remove_dir_all(dir).unwrap();
    }
}
