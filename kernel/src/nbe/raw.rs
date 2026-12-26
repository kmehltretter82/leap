//! Checked applications in one declaration attempt. An application retains
//! both children, including an argument the function may discard.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    Local(V),
    Suspended(Expr, EnvId),
    App(u32, u32),
}

#[derive(Default)]
pub(super) struct Applications {
    source: FxHashMap<(Expr, EnvId), u32>,
    nodes: FxHashMap<Node, u32>,
    types: Vec<Option<V>>,
}

impl Applications {
    fn build(&mut self, view: View<'_, '_>, env: EnvId, e: Expr, depth: u32) -> Option<u32> {
        // Bound both recursion and scratch space. An unsupported subtree
        // leaves its parent to the ordinary checker.
        if depth == 0 || self.source.len() >= 32768 {
            return None;
        }
        let p = view.packed(e);
        let env = if p.meta().short_bound() == 0 { view.root_of(env) } else { env };
        if let Some(&v) = self.source.get(&(e, env)) {
            return Some(v);
        }
        let node = match p.kind() {
            PackedKind::App => {
                let (f, a) = p.binary();
                let f = self.build(view, env, f, depth - 1)?;
                let a = self.build(view, env, a, depth - 1)?;
                Node::App(f, a)
            }
            PackedKind::Bound => {
                let x = view.lookup(env, p.unary()).ok()?;
                match view.val(x) {
                    Val::Neutral(Head::Var(_, _) | Head::Let(_, _), 0) => Node::Local(x),
                    _ => return None,
                }
            }
            _ => Node::Suspended(e, env),
        };
        let v = *self.nodes.entry(node).or_insert_with(|| {
            let v = id(self.types.len());
            self.types.push(None);
            v
        });
        self.source.insert((e, env), v);
        Some(v)
    }
}

impl Engine<'_> {
    pub(super) fn raw_application(&mut self, env: EnvId, e: Expr) -> Option<usize> {
        if self.in_region() || self.first_trial_env != NONE || self.probe.is_some() {
            return None;
        }
        let mut apps = self.applications.take().unwrap_or_default();
        let result = apps.build(self.view(), env, e, 64);
        self.applications = Some(apps);
        result.map(|i| i as usize)
    }

    pub(super) fn raw_type(&self, slot: usize) -> Option<V> {
        self.applications.as_ref()?.types[slot]
    }

    pub(super) fn publish_raw(&mut self, slot: usize, t: V) {
        self.applications.as_mut().unwrap().types[slot] = Some(t);
    }
}
