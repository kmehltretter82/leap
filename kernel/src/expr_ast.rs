//! Expression constructors.
use num_bigint::BigUint;
use std::sync::Arc;
#[path = "universe_args.rs"]
pub mod universe_args;
pub use universe_args::UniverseArgs;

#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub enum Node {
    Bound(u32),
    Free(u32),
    Sort(u32),
    Const(u32, UniverseArgs),
    App(u32, u32),
    /// Domain, body, binder name and binder information (0 through 3 in Lean order).
    Lam(u32, u32, u32, u8),
    Pi(u32, u32, u32, u8),
    /// Type, value, body, binder name and whether the value is hidden in the body.
    Let(u32, u32, u32, u32, bool),
    Proj(u32, u32, u32),
    Nat(Arc<BigUint>),
    Str(Arc<String>),
    ByteArray(Arc<Vec<u8>>),
}

impl Node {
    pub fn lam(domain: u32, body: u32) -> Self {
        Self::Lam(domain, body, 0, 0)
    }
    pub fn pi(domain: u32, body: u32) -> Self {
        Self::Pi(domain, body, 0, 0)
    }
    pub fn let_(ty: u32, value: u32, body: u32) -> Self {
        Self::Let(ty, value, body, 0, false)
    }
}
