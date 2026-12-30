//! Lean core's E-matching argument dispatch, retaining its assignment and equality operations.
#![forbid(unsafe_code)]
use super::{MetaHost, terms};
use crate::core::Core;
use lean_rt::{interp::{R, Rt}, obj::*, typed::Erased, view::{IoResult, List, Prod, StRef}, views::{self as lean, ExprView}};

type H<C> = MetaHost<C>;

mod attr_support;
pub(super) use attr_support::{GrindAttrSimprocsCache, SymbolPrioCache, ematch_record_entries};
mod congruence;
mod maps;
mod ematch;
mod simprocs;
pub(super) use simprocs::Simprocs;
mod nodes;
mod timestamps;

struct ExprKeys;

impl<T> super::phm::Keys<T> for ExprKeys {
    type Error = std::convert::Infallible;
    fn hash(&mut self, key: Ref<T>) -> Result<u64, Self::Error> { Ok((key.addr() >> 3) as u64) }
    fn equal(&mut self, key: Ref<T>, other: Ref<T>) -> Result<bool, Self::Error> { Ok(key.same(other)) }
}

lean_rt::prim! {
    /// `GoalM`'s reduced argument form: parent, child, goal reference, world.
    fn register_parent[C: Core](rt: H<C>) for lean_rt::overrides::GrindRegisterParentredArg => (parent, child, goal_ref, _w) -> Obj<IoResult<Any>> {
        let goal = goal_ref.get(rt).to_owned();
        let found = lean_rt::calls::grind_root(rt, goal.borrow(), child.borrow())?;
        let root = found.borrow().get().unwrap_or(child.borrow()).to_owned();
        let map = goal.borrow().to_goal_state().parents();
        let hash = (root.borrow().addr() >> 3) as u64;
        let old = super::phm::phm_find(map, hash, |other| Ok::<_, std::convert::Infallible>(root.borrow().same(other)))
            .unwrap().map(|(_, value)| value.to_owned());
        let p_hash = (parent.borrow().addr() >> 3) as u64;
        let parents = match old {
            Some(ps) => {
                if super::phm::phm_find(ps.borrow().elem_set(), p_hash, |other| Ok::<_, std::convert::Infallible>(parent.borrow().same(other.erase()))).unwrap().is_some() {
                    return Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(0)));
                }
                let mut ps = ps.into_mut();
                let p = parent.clone();
                ps.update_parents(|list| Obj::<List<lean::Expr>>::cons(p, list));
                let p_key = parent.erase().downcast::<lean::ExprPtr>().unwrap_or_else(|_| unreachable!("ExprPtr is Expr"));
                ps.update_elem_set(|set| super::phm::phm_insert(&mut ExprKeys, set, p_hash, 1, p_key, Obj::scalar(0)).unwrap());
                ps.into_obj()
            }
            None => {
                let empty_set = Obj::<lean::PhmNode<lean::ExprPtr, Any>>::entries(
                    Obj::array_of((0..32).map(|_| Obj::<lean::PhmEntry<lean::ExprPtr, Any, lean::PhmNode<lean::ExprPtr, Any>>>::null())),
                );
                let p_key = parent.clone().erase().downcast::<lean::ExprPtr>().unwrap_or_else(|_| unreachable!("ExprPtr is Expr"));
                let elem_set = super::phm::phm_insert(&mut ExprKeys, empty_set, p_hash, 1, p_key, Obj::scalar(0)).unwrap();
                let list = Obj::<List<lean::Expr>>::cons(parent, Obj::<List<lean::Expr>>::list_of(std::iter::empty()));
                Obj::<lean::GrindParentSet>::new(list, elem_set)
            }
        };
        drop(found);
        drop(goal);
        goal_ref.modify(rt, |goal| {
            let mut goal = goal.into_mut();
            goal.update_to_goal_state(|state| {
                let mut state = state.into_mut();
                state.update_parents(|map| super::phm::phm_insert(&mut ExprKeys, map, hash, 1, root, parents).unwrap());
                state.into_obj()
            });
            (goal.into_obj(), ())
        })?;
        Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(0)))
    }
}

/// The grind annotations tested by its expression traversals are exact application spines; metadata
/// is not transparent to `Expr.isAppOfArity`.
fn annotation_of<C: Core, const KIND: u8>(rt: &mut Rt<H<C>>, mut head: Ref<lean::Expr>) -> R<bool> {
    let (name, arity): (&[u8], _) = match KIND {
        0 => (b"simpMatchDiscrsOnly", 2),
        1 => (b"PreMatchCond", 1),
        2 => (b"MatchCond", 1),
        _ => unreachable!(),
    };
    for _ in 0..arity {
        let ExprView::App(app) = head.view(rt)? else { return Ok(false); };
        head = app.fn_(rt)?;
    }
    let ExprView::Const(constant) = head.view(rt)? else { return Ok(false); };
    Ok(congruence::named(constant.decl_name(rt)?, &[name, b"Grind", b"Lean"]))
}

macro_rules! annotation_prims {
    ($name:ident, $boxed:ident, $kind:literal, $sig:ident, $boxed_sig:ident) => {
        lean_rt::prim! {
            fn $name[C: Core](rt: H<C>) for lean_rt::overrides::$sig => (e) -> bool {
                annotation_of::<C, $kind>(rt, e)
            }
        }

        lean_rt::prim! {
            fn $boxed[C: Core](rt: H<C>) for lean_rt::overrides::$boxed_sig => (e) -> Obj {
                Ok(Obj::scalar(usize::from(annotation_of::<C, $kind>(rt, e.borrow())?)))
            }
        }
    };
}
annotation_prims!(simp_match_discrs_only, simp_match_discrs_only_boxed, 0, GrindIsSimpMatchDiscrsOnly, GrindIsSimpMatchDiscrsOnlyBoxed);
annotation_prims!(pre_match_cond, pre_match_cond_boxed, 1, GrindIsPreMatchCond, GrindIsPreMatchCondBoxed);
annotation_prims!(match_cond, match_cond_boxed, 2, GrindIsMatchCond, GrindIsMatchCondBoxed);

thread_local! {
    static PARAM_CODE_ACTION: Obj<lean::Name> = Obj::<lean::Name>::of_str("grind.param.codeAction");
}

lean_rt::prim! {
    /// Lean.Meta.Grind.save in EMatchTheorem.lean. The modifier search always runs in Lean.
    /// For a silent parameter its only observable result is the first successful theorem:
    /// the first pattern is necessarily new and later candidates cannot replace it.
    fn save_pattern[C: Core](rt: H<C>) for lean_rt::overrides::GrindSave =>
        (syntax, thm, is_param, min_indexable, state, mctx, ms, core, cs, world) -> Obj<IoResult<Prod<Any, lean::GrindSelectState>>> {
        if !is_param || PARAM_CODE_ACTION.with(|key| super::options::bool_in(core.to_cold().options(), key.borrow(), false)) {
            return rt.fallback_fn((syntax, thm, is_param, min_indexable, state, mctx, ms, core, cs, world));
        }
        let state = if state.borrow().thms().is_empty() {
            let mut s = state.into_mut();
            s.update_thms(|thms| thms.push(thm));
            s.into_obj()
        } else {
            state
        };
        Ok(Obj::<IoResult<_>>::ok(Obj::pair(Obj::scalar(0), state)))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    congruence::register(rt);
    maps::register(rt);
    nodes::register(rt);
    timestamps::register(rt);
    rt.over_sig(simp_match_discrs_only::<C>());
    rt.over_sig(simp_match_discrs_only_boxed::<C>());
    rt.over_sig(pre_match_cond::<C>());
    rt.over_sig(pre_match_cond_boxed::<C>());
    rt.over_sig(match_cond::<C>());
    rt.over_sig(match_cond_boxed::<C>());
    simprocs::register(rt);
    ematch::register(rt);
    rt.over_sig(register_parent::<C>());
    rt.over_sig(save_pattern::<C>());
}

#[cfg(test)]
mod tests;
