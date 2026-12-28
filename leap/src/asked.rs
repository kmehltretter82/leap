#![forbid(unsafe_code)]
//! What the elaboration of a module asked its imports for. A module whose imports only gained declarations keeps its
//! result if it never asked for one of the new names and never listed what its imports hold.
//!
//! A name is asked for by interning it ([`crate::name::Names`]), so a module's names are those its process interned
//! since the recording began. A lookup that finds no name without interning it notes the name's hash here. A reader
//! ([`crate::name::PublishedNames::branch`]) interns into a table of its own and hands in its names when it is released.
//! An access that shows a declaration without its name leaves a mark ([`listed`]).
//!
//! The state is the process's: a build elaborates a module in a process of its own, or a few one after another, whose
//! later ones then count the earlier ones' names as theirs.
use rustc_hash::FxHashSet;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::{Acquire, Relaxed, Release}};
use std::sync::{Mutex, OnceLock};

static ON: AtomicBool = AtomicBool::new(false);
/// The names whose constants were looked up, a bit each, by their numbers in the process.
static GOT: OnceLock<Box<[AtomicU64]>> = OnceLock::new();
/// How many names [`GOT`] has room for.
const GOT_NAMES: usize = 1 << 26;
thread_local! {
    /// The extension that the thread asks for one name ([`by_name`]).
    static ASKING: Cell<Option<&'static str>> = const { Cell::new(None) };
}
static STATE: Mutex<State> = Mutex::new(State { before: Vec::new(), names: Vec::new(), missed: None, proofs: BTreeSet::new(), readers: 0, listed: BTreeMap::new() });

/// The mark of a module that read where an imported declaration lies in its source file. It matters only where one moved.
pub(crate) const SOURCE_RANGE: &str = "a source range";
/// The mark of a module that read which modules an import uses. It matters only where that changed.
pub(crate) const MODULE_USES: &str = "the modules an import uses";

/// The mark of a module that read what an import imports itself. It matters only where that changed.
pub(crate) const MODULE_IMPORTS: &str = "the imports of an import";

/// The mark of a module that got the entries of extension `ext` as a whole, or, with ` in ` and its name, those of one
/// module. It matters only where they changed.
pub(crate) fn entries_of(ext: &str) -> String { format!("entries of {ext}") }

struct State {
    /// Lean's hashes of the names that readers interned before the process began to build modules, loading what they import.
    before: Vec<u64>,
    /// Lean's hashes of the names that readers interned.
    names: Vec<u64>,
    /// Lean's hashes of the names that a lookup did not find.
    missed: Option<FxHashSet<u64>>,
    /// The terms of artifacts ([`proof_id`]) that were read after the declarations they are in.
    proofs: BTreeSet<u64>,
    /// The readers that did not hand in their names yet.
    readers: usize,
    /// The marks, each with how often it was left.
    listed: BTreeMap<String, u64>,
}

/// A module's record.
pub(crate) struct Asked {
    /// Lean's hashes of the names that readers interned before the process began to build modules.
    pub(crate) before: Vec<u64>,
    /// Lean's hashes of the names that readers interned, and of those whose code ran ([`lean_rt::interp::bound`]).
    pub(crate) names: Vec<u64>,
    /// Lean's hashes of the names that a lookup did not find. A lookup of a longer name stops at the first part that is
    /// missing, so a name with such a part counts as asked for.
    pub(crate) missed: Vec<u64>,
    /// The proofs that were read, or what they mention ([`proof_id`]). Types and values that were read late are among them.
    pub(crate) proofs: BTreeSet<u64>,
    pub(crate) listed: BTreeMap<String, u64>,
    /// Readers that still hold names of their own: with one, the record is incomplete.
    pub(crate) readers: usize,
}

/// Record from here on: from the start of a process, as what it asks for before it forks stays with those it forks.
pub(crate) fn begin() {
    lean_rt::interp::record_bound();
    GOT.get_or_init(|| (0..GOT_NAMES / 64).map(|_| AtomicU64::new(0)).collect());
    ON.store(true, Release);
}

/// The process builds modules from here on. The names of what it has loaded are known, and none of them was asked for but by the
/// lookups that are noted.
pub(crate) fn builds_begin() {
    if !on() { return; }
    let mut state = STATE.lock().unwrap();
    let names = std::mem::take(&mut state.names);
    state.before.extend(names);
    lean_rt::interp::record_calls();
}

#[inline(always)]
pub(crate) fn on() -> bool { ON.load(Acquire) }

/// The constant of name `n` was looked up, or something that is kept of it.
#[inline(always)]
pub(crate) fn got(n: crate::name::Name) {
    if on() { note(n); }
}

#[cold]
fn note(n: crate::name::Name) {
    let i = n.0 as usize;
    match GOT.get().and_then(|got| got.get(i / 64)) {
        Some(word) => if word.load(Relaxed) >> (i % 64) & 1 == 0 { word.fetch_or(1 << (i % 64), Relaxed); }
        None => listed("a name beyond the table of names"),
    }
}

/// The numbers of the names whose constants were looked up.
pub(crate) fn got_names() -> Vec<u32> {
    let words = GOT.get().map_or(&[][..], |got| got).iter().enumerate();
    words.flat_map(|(w, word)| {
        let mut left = word.load(Relaxed);
        std::iter::from_fn(move || (left != 0).then(|| { let i = left.trailing_zeros(); left &= left - 1; w as u32 * 64 + i }))
    }).collect()
}

/// The record so far, or nothing where none is made.
pub(crate) fn so_far() -> Option<Asked> {
    if !on() { return None; }
    let state = STATE.lock().unwrap();
    Some(Asked {
        before: state.before.clone(),
        names: state.names.iter().copied().chain(lean_rt::interp::bound()).collect(),
        missed: state.missed.iter().flatten().copied().collect(),
        proofs: state.proofs.clone(),
        listed: state.listed.clone(),
        readers: state.readers,
    })
}

/// `hash` is a name that was looked up without being interned, by Lean's hash.
#[inline]
pub(crate) fn missed(hash: impl FnOnce() -> u64) {
    if on() { STATE.lock().unwrap().missed.get_or_insert_default().insert(hash()); }
}

/// The term at `node` of `artifact` is read, or what it mentions.
#[inline]
pub(crate) fn proof(artifact: &crate::artifact::Hash, node: u32) {
    if on() { STATE.lock().unwrap().proofs.insert(proof_id(artifact, node)); }
}

/// What stands in a record for the proof at `node` of `artifact`.
pub(crate) fn proof_id(artifact: &crate::artifact::Hash, node: u32) -> u64 {
    u64::from_le_bytes(artifact[..8].try_into().expect("8 bytes")) ^ u64::from(node).wrapping_mul(0x9E37_79B9_7F4A_7C15)
}

pub(crate) fn reader_begins() {
    if on() { STATE.lock().unwrap().readers += 1; }
}

/// A reader is released, with the hashes of the names it interned.
pub(crate) fn reader_ends(hashes: impl Iterator<Item = u64>) {
    if !on() { return; }
    let mut state = STATE.lock().unwrap();
    state.names.extend(hashes);
    state.readers -= 1;
}

/// The module went through a part of what its imports hold, `what`, and may have seen a declaration it did not name.
#[inline]
pub(crate) fn listed(what: &str) {
    if on() { *STATE.lock().unwrap().listed.entry(what.to_owned()).or_default() += 1; }
}

/// Run `ask`, code of Lean's that gets the state of extension `ext` and looks up one name in it, which the caller records:
/// the state is not listed.
#[inline]
pub(crate) fn by_name<T>(ext: &'static str, ask: impl FnOnce() -> T) -> T {
    if !on() { return ask(); }
    let before = ASKING.replace(Some(ext));
    let found = ask();
    ASKING.set(before);
    found
}

/// Whether the thread asks extension `ext` for one name.
pub(crate) fn asking(ext: &str) -> bool { ASKING.get() == Some(ext) }
