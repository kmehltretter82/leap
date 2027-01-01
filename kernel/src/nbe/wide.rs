//! Support of frozen terms and interned sparse prefixes for checked inference.
//! The two tables share one allowance for all native attempts at a declaration.
use super::{EnvId, Expr, FxHashMap, pack};
use crate::{error::Error, limits::Budget};
use std::mem::size_of;

#[derive(Default)]
pub(super) struct Usage {
    pub(super) live: usize,
    pub(super) peak: usize,
}

impl Usage {
    fn add(&mut self, n: usize) {
        self.live += n;
        self.peak = self.peak.max(self.live);
    }
}

// A step is one traversal action, one prefix of at most 64 cells, or
// one entry redistributed during a split. Even cache hits spend work.
const STEPS: u32 = 1 << 27;
const ENTRIES: u32 = 1 << 24;
// Allow for one operation between size checks: a traversal block or a split distributing at most 512 entries.
const ADMIT: usize = (512 << 20) - (64 << 10);

pub(super) struct WideReads {
    steps: u32,
    entries: u32,
    frames: Words,
    words: Words,
}

impl WideReads {
    pub(super) fn new(usage: &mut Usage) -> Box<Self> {
        usage.add(size_of::<Self>());
        Box::new(Self {
            steps: 0,
            entries: 0,
            frames: Words::default(),
            words: Words::default(),
        })
    }

    pub(super) fn available(&self, usage: &Usage) -> bool {
        self.steps < STEPS && self.entries < ENTRIES && usage.live < ADMIT
    }

    pub(super) fn step(&mut self, usage: &Usage, budget: &mut Budget) -> Result<bool, Error> {
        budget.check_cancel()?;
        Ok(self.debit(usage))
    }

    pub(super) fn debit(&mut self, usage: &Usage) -> bool {
        if !self.available(usage) {
            return false;
        }
        self.steps += 1;
        true
    }

    pub(super) fn get(&self, e: Expr) -> Option<u64> {
        self.words.get(u64::from(e))
    }

    pub(super) fn frame(&self, parent: EnvId, hash: u32) -> Option<EnvId> {
        self.frames.get(pack(parent.0, hash)).map(|id| EnvId(id as u32))
    }

    pub(super) fn remember_frame(
        &mut self,
        parent: EnvId,
        hash: u32,
        id: EnvId,
        usage: &mut Usage,
        budget: &mut Budget,
    ) -> Result<bool, Error> {
        self.frames.insert(pack(parent.0, hash), u64::from(id.0), &mut self.steps, &mut self.entries, usage, budget)
    }

    pub(super) fn insert(
        &mut self,
        e: Expr,
        mask: u64,
        usage: &mut Usage,
        budget: &mut Budget,
    ) -> Result<bool, Error> {
        self.words.insert(u64::from(e), mask, &mut self.steps, &mut self.entries, usage, budget)
    }
}

impl Words {
    fn get(&self, key: u64) -> Option<u64> {
        let mut bits = route(key);
        let mut node = self;
        while let Words::Branch(children) = node {
            node = &children[(bits >> 60) as usize];
            bits <<= 4;
        }
        let Words::Leaf(map) = node else { unreachable!() };
        map.get(&key).copied()
    }

    fn insert(
        &mut self,
        key: u64,
        mask: u64,
        steps: &mut u32,
        entries: &mut u32,
        usage: &mut Usage,
        budget: &mut Budget,
    ) -> Result<bool, Error> {
        let mut node = &mut *self;
        let mut shift = 60u32;
        loop {
            if usage.live >= ADMIT || *entries >= ENTRIES {
                return Ok(false);
            }
            if let Words::Leaf(map) = node {
                if map.len() < 512 {
                    put(map, key, mask, usage);
                    *entries += 1;
                    return Ok(true);
                }
                // A poll bounds redistribution even if consecutive splits
                // all select the same child. No existing entry is evicted.
                budget.check_cancel()?;
                if STEPS - *steps < 512 {
                    *steps = STEPS;
                    return Ok(false);
                }
                *steps += 512;
                let old_live = usage.live;
                usage.add(size_of::<[Words; 16]>());
                let mut children = Box::new(std::array::from_fn::<_, 16, _>(|_| Words::default()));
                for (i, (&k, &v)) in map.iter().enumerate() {
                    if i % 32 == 31
                        && let Err(error) = budget.check_cancel()
                    {
                        // Only the original bucket survives a cancelled split.
                        usage.live = old_live;
                        return Err(error);
                    }
                    let child = ((route(k) >> shift) & 15) as usize;
                    let Words::Leaf(dest) = &mut children[child] else {
                        unreachable!()
                    };
                    put(dest, k, v, usage);
                }
                usage.live -= bytes(map.len());
                *node = Words::Branch(children);
            }
            let Words::Branch(children) = node else { unreachable!() };
            node = &mut children[((route(key) >> shift) & 15) as usize];
            shift = shift.saturating_sub(4);
        }
    }
}

enum Words {
    Leaf(FxHashMap<u64, u64>),
    Branch(Box<[Words; 16]>),
}

impl Default for Words {
    fn default() -> Self {
        Self::Leaf(FxHashMap::default())
    }
}

// Odd multiplication is a permutation. Each split fixes four more bits
// of the route, so distinct keys always separate within sixteen levels.
fn route(key: u64) -> u64 {
    key.wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

// A leaf starts empty, never removes a key and splits at 512 entries.
// Reserve for one more key: hashbrown can grow a full table even on a
// replacement. Four buckets hold three entries, then the load is 7/8.
// Include the control byte per bucket and the trailing control group.
fn bytes(len: usize) -> usize {
    if len == 0 {
        0
    } else {
        (len + len / 7 + 2).next_power_of_two() * (size_of::<(u64, u64)>() + 1) + 16
    }
}

fn put(map: &mut FxHashMap<u64, u64>, key: u64, value: u64, usage: &mut Usage) {
    let before = map.len();
    map.insert(key, value);
    // Count both allocations at the peak even when the length is unchanged.
    usage.add(bytes(map.len()));
    usage.live -= bytes(before);
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum Step {
    Visit(Expr),
    Shift(Expr),
    Finish(Expr, u64),
}
const BLOCK: usize = 256;

/// A deep term cannot cause a large stack reallocation between polls.
#[derive(Default)]
pub(super) struct Pending(std::collections::LinkedList<Vec<Step>>);

impl Pending {
    pub(super) fn push(&mut self, step: Step, usage: &mut Usage) {
        if self.0.back().is_none_or(|v| v.len() == BLOCK) {
            let v = Vec::with_capacity(BLOCK);
            usage.add(Self::bytes());
            self.0.push_back(v);
        }
        self.0.back_mut().unwrap().push(step);
    }

    pub(super) fn pop(&mut self, usage: &mut Usage) -> Option<Step> {
        if self.0.back()?.is_empty() {
            self.0.pop_back().unwrap();
            usage.live -= Self::bytes();
        }
        match self.0.back_mut() {
            Some(block) => block.pop(),
            None => None,
        }
    }

    pub(super) fn release(self, usage: &mut Usage) {
        for _ in self.0 {
            usage.live -= Self::bytes();
        }
    }

    fn bytes() -> usize {
        size_of::<Vec<Step>>() + 2 * size_of::<usize>() + BLOCK * size_of::<Step>()
    }
}

#[cfg(test)]
include!("../../tests/unit/nbe/wide.rs");
