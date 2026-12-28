//! What becomes of the state that a proof can change when it runs in a child process: nothing the module does after the
//! proof may depend on state that the child keeps to itself. [`proof_state!`] lists every field, so that a new one does
//! not compile before its author decides which of these it is, and does what that asks.

/// The fields of a type of the elaborator's state, all of them, by what becomes of a proof's changes:
///
/// - `given_back`: they are in the child's answer (`elab::lean_meta::proof_worker::Output`, with the messages and what
///   the child observed), or the child notices them and gives the proof back. A field added here needs one of the two.
/// - `ends`: the state belongs to the proof, its declaration or its command, which begin with their own or put back what
///   they found.
/// - `fixed`: a proof does not change it.
/// - `remade`: answers kept to save time. Without one the same answer is made again.
/// - `numbers`: counters, clocks and identities that no result shows.
#[macro_export]
macro_rules! proof_state {
    (
        [$($generics:tt)*] $ty:ty as $name:ident;
        given_back: $($given_back:ident),* ;
        ends: $($ends:ident),* ;
        fixed: $($fixed:ident),* ;
        remade: $($remade:ident),* ;
        numbers: $($numbers:ident),* ;
    ) => {
        const _: () = {
            #[allow(dead_code)]
            fn every_field<$($generics)*>(state: &$ty) {
                let $name { $($given_back: _,)* $($ends: _,)* $($fixed: _,)* $($remade: _,)* $($numbers: _,)* } = state;
            }
        };
    };
}
