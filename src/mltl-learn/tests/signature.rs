//! Signatures from the search agree with the verified evaluator on every
//! suffix of every trace (including the empty suffix), for every distinct
//! formula the search keeps.
use std::collections::HashSet;

use mltl_learn::search::{enumerate_all, learn, Config, Sample};

/// Deterministic pseudo-random traces (xorshift).
fn traces(seed: u64, count: usize, max_len: usize, atoms: usize) -> Vec<Vec<HashSet<usize>>> {
    let mut x = seed;
    let mut next = move || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x
    };
    (0..count)
        .map(|_| {
            let len = (next() % (max_len as u64 + 1)) as usize;
            (0..len).map(|_| (0..atoms).filter(|_| next() % 2 == 0).collect()).collect()
        })
        .collect()
}

fn agree(seed: u64, max_size: usize, bound: Option<usize>) {
    let ts = traces(seed, 12, 6, 2);
    let refs: Vec<&[HashSet<usize>]> = ts.iter().map(|t| t.as_slice()).collect();
    let cfg = Config { max_size, max_bound: bound, max_formulas: 200_000, complen_cap: false, ..Config::default() };
    let (lay, all) = enumerate_all(&refs, 2, &cfg);
    assert!(all.len() > 100, "too few formulas: {}", all.len());
    let empty: Vec<HashSet<usize>> = Vec::new();
    for (f, s) in &all {
        assert_eq!(lay.at(s, 0, usize::MAX), mltl::eval(f, &empty), "empty suffix: {f:?}");
        for (t, tr) in ts.iter().enumerate() {
            for m in 0..tr.len() {
                assert_eq!(lay.at(s, t, m), mltl::eval(f, &tr[m..]), "trace {t}, suffix {m}: {f:?}");
            }
        }
    }
}

#[test]
fn signatures_match_evaluator_size3() {
    agree(0x9e37_79b9_7f4a_7c15, 3, None);
}

#[test]
fn signatures_match_evaluator_size4_bounded() {
    agree(12345, 4, Some(3));
}

#[test]
fn signatures_match_evaluator_bound_past_traces() {
    // Bounds beyond every trace exercise the past-end (empty-suffix) cases.
    agree(777, 3, Some(9));
}

#[test]
fn learns_simple_target() {
    // Label random traces by G[0,2] (p0 -> F[0,1] p1) and learn it back.
    let mut cx = mltl::Context::new();
    let target = cx.parse_formula("G[0,2] (p0 -> F[0,1] p1)").unwrap().into_formula();
    let ts = traces(42, 80, 8, 2);
    let (pos, neg): (Vec<_>, Vec<_>) = ts.iter().map(|t| t.as_slice()).partition(|t| mltl::eval(&target, t));
    let sample = Sample { pos, neg };
    let out = learn(&sample, 2, &Config { max_size: 6, complen_cap: false, ..Config::default() }).unwrap();
    assert_eq!(out.errors, 0, "{}", cx.display(&out.formula));
    assert!(out.size <= 6);
}

/// Root solving (thresholds, largest size never stored) finds formulas of
/// the same smallest size as storing and checking every formula. Labels
/// come from several targets, on random traces including empty and short
/// ones, so the past-end cases of every threshold are exercised.
#[test]
fn root_solving_matches_plain_search() {
    let targets = [
        "F[1,3] p0",
        "G[0,2] p1",
        "p0 U[1,3] p1",
        "p0 R[0,2] p1",
        "p0 R[2,2] p1",
        "!p0 U[0,0] p1",
        "G[0,2] (p0 -> F[0,1] p1)",
        "p0 & G[1,4] p1",
        "(p0 R[1,3] p1) | F[2,2] p0",
        "F[0,2] (p0 U[1,2] p1)",
        "G[1,1] (p1 R[0,1] p0)",
    ];
    let mut found_by_size = [0usize; 6];
    for (k, text) in targets.iter().enumerate() {
        let mut cx = mltl::Context::new();
        let target = cx.parse_formula(text).unwrap().into_formula();
        for seed in 1..=4u64 {
            let ts = traces(seed * 7919 + k as u64, 120, 7, 2);
            let (pos, neg): (Vec<_>, Vec<_>) = ts.iter().map(|t| t.as_slice()).partition(|t| mltl::eval(&target, t));
            let sample = Sample { pos, neg };
            let base = Config { max_size: 5, max_formulas: 3_000_000, complen_cap: false, ..Config::default() };
            let fast = learn(&sample, 2, &base).unwrap();
            let slow = learn(&sample, 2, &Config { root_solve: false, ..base }).unwrap();
            let what = format!("target {text}, seed {seed}: fast {} ({}), slow {} ({})",
                cx.display(&fast.formula), fast.size, cx.display(&slow.formula), slow.size);
            assert_eq!(fast.errors == 0, slow.errors == 0, "{what}");
            if slow.errors == 0 {
                assert_eq!(fast.size, slow.size, "{what}");
                found_by_size[slow.size] += 1;
            }
        }
    }
    eprintln!("perfect formulas found, by size: {found_by_size:?}");
    // The comparison must cover formulas big enough to have temporal roots.
    assert!(found_by_size[3] + found_by_size[4] + found_by_size[5] >= 15, "{found_by_size:?}");
}

/// `complen_mltl`, for checking the cap.
fn complen(f: &mltl::Formula) -> usize {
    use mltl::Mltl::*;
    match f {
        True | False | Prop(_) => 1,
        Not(x) => complen(x),
        And(l, r) | Or(l, r) => complen(l).max(complen(r)),
        Future(_, b, x) | Global(_, b, x) => b + complen(x),
        Until(l, _, b, r) | Release(l, _, b, r) => b + (complen(l).saturating_sub(1)).max(complen(r)),
    }
}

/// Nonempty random traces, labelled by `target`, with every `flip`-th label
/// flipped (0 = no noise).
fn labelled(target: &str, seed: u64, count: usize, flip: usize) -> (Vec<Vec<HashSet<usize>>>, Vec<bool>) {
    let mut cx = mltl::Context::new();
    let f = cx.parse_formula(target).unwrap().into_formula();
    let ts: Vec<_> = traces(seed, count * 2, 9, 2).into_iter().filter(|t| t.len() >= 4).take(count).collect();
    let labels = ts.iter().enumerate().map(|(i, t)| mltl::eval(&f, t) ^ (flip > 0 && i % flip == 0)).collect();
    (ts, labels)
}

fn split<'a>(ts: &'a [Vec<HashSet<usize>>], labels: &[bool]) -> Sample<'a> {
    let pos = ts.iter().zip(labels).filter(|(_, &l)| l).map(|(t, _)| t.as_slice()).collect();
    let neg = ts.iter().zip(labels).filter(|(_, &l)| !l).map(|(t, _)| t.as_slice()).collect();
    Sample { pos, neg }
}

/// With the complen cap, answers fit the shortest trace, and root solving
/// agrees with storing everything.
#[test]
fn complen_cap_respected() {
    for (k, target) in ["F[1,6] p0", "p0 U[0,5] p1", "G[0,2] (p0 | F[1,2] p1)", "p1 R[2,7] p0"].iter().enumerate() {
        let (ts, labels) = labelled(target, 31 + k as u64, 100, 0);
        let sample = split(&ts, &labels);
        let shortest = ts.iter().map(|t| t.len()).min().unwrap();
        let base = Config { max_size: 5, max_formulas: 3_000_000, ..Config::default() };
        let fast = learn(&sample, 2, &base).unwrap();
        let slow = learn(&sample, 2, &Config { root_solve: false, ..base }).unwrap();
        assert!(complen(&fast.formula) <= shortest, "{target}: {:?} complen {} > {shortest}", fast.formula, complen(&fast.formula));
        assert!(complen(&slow.formula) <= shortest, "{target}: {:?}", slow.formula);
        assert_eq!(fast.errors, slow.errors, "{target}");
        if fast.errors == 0 {
            assert_eq!(fast.size, slow.size, "{target}");
        }
    }
}

/// Noisy labels: the fewest-errors answer from root solving (thresholds,
/// largest size never stored) has exactly as few errors as the best of all
/// stored formulas when everything is stored.
#[test]
fn noisy_min_errors_match_plain_search() {
    for (k, target) in ["F[0,3] (p0 & p1)", "p0 U[1,4] p1", "G[1,3] p0 | p1", "!p0 R[0,3] p1"].iter().enumerate() {
        for flip in [7, 13] {
            let (ts, labels) = labelled(target, 101 + k as u64, 90, flip);
            let sample = split(&ts, &labels);
            let base = Config { max_size: 4, max_formulas: 3_000_000, ..Config::default() };
            let fast = learn(&sample, 2, &base).unwrap();
            let slow = learn(&sample, 2, &Config { root_solve: false, ..base }).unwrap();
            assert!(slow.errors > 0, "{target}/{flip}: noise should prevent a perfect fit at size 4");
            assert_eq!(fast.errors, slow.errors, "{target}, flip {flip}: fast {:?} slow {:?}", fast.formula, slow.formula);
        }
    }
}

/// Prefix merging (compare a formula only where a capped formula can look)
/// is exact: same fewest errors as storing every formula without it, on
/// clean and noisy labels, and it never keeps more formulas.
#[test]
fn prefix_merge_matches_unmerged() {
    let targets = ["F[1,6] p0", "p0 U[0,5] p1", "G[0,2] (p0 | F[1,2] p1)", "p1 R[2,7] p0", "F[0,3] (p0 & p1)"];
    for (k, target) in targets.iter().enumerate() {
        for flip in [0, 9] {
            let (ts, labels) = labelled(target, 211 + k as u64, 90, flip);
            let sample = split(&ts, &labels);
            let base = Config { max_size: 5, max_formulas: 3_000_000, ..Config::default() };
            let merged = learn(&sample, 2, &base).unwrap();
            let plain = learn(&sample, 2, &Config { prefix_merge: false, root_solve: false, ..base.clone() }).unwrap();
            let merged_slow = learn(&sample, 2, &Config { root_solve: false, ..base }).unwrap();
            assert_eq!(merged.errors, plain.errors, "{target}/{flip}: merged {:?} plain {:?}", merged.formula, plain.formula);
            assert_eq!(merged_slow.errors, plain.errors, "{target}/{flip}");
            if plain.errors == 0 {
                assert_eq!(merged.size, plain.size, "{target}/{flip}");
            }
            let kept = |o: &mltl_learn::search::Outcome| o.stats.kept_by_size.iter().sum::<usize>();
            assert!(kept(&merged_slow) <= kept(&plain), "{target}/{flip}: {} > {}", kept(&merged_slow), kept(&plain));
        }
    }
}

/// Fixed-length traces and few of them, where formulas of different complen
/// often agree on the shared positions: prefix merging (complen-aware) still
/// reaches the same fewest errors and size as no merging.
#[test]
fn prefix_merge_fixed_length_few_traces() {
    let targets = ["F[2,4] p0", "G[0,3] (p0 | p1)", "p0 U[1,3] p1", "F[0,1] (p0 & F[1,2] p1)", "p1 R[0,4] p0", "G[1,2] F[0,2] p1"];
    let mut cx = mltl::Context::new();
    for (k, target) in targets.iter().enumerate() {
        let f = cx.parse_formula(target).unwrap().into_formula();
        for (count, len) in [(6, 6), (10, 7), (16, 8)] {
            for flip in [0, 3] {
                let seed = 400 + 10 * k as u64 + len as u64;
                let ts: Vec<Vec<HashSet<usize>>> = traces(seed, count * 4, 12, 2)
                    .into_iter()
                    .filter(|t| t.len() >= len)
                    .map(|t| t[..len].to_vec())
                    .take(count)
                    .collect();
                let labels: Vec<bool> = ts.iter().enumerate().map(|(i, t)| mltl::eval(&f, t) ^ (flip > 0 && i % flip == 0)).collect();
                let sample = split(&ts, &labels);
                let base = Config { max_size: 6, max_formulas: 3_000_000, ..Config::default() };
                let merged = learn(&sample, 2, &base).unwrap();
                let plain = learn(&sample, 2, &Config { prefix_merge: false, ..base.clone() }).unwrap();
                let merged_slow = learn(&sample, 2, &Config { root_solve: false, max_size: 5, ..base.clone() }).unwrap();
                let plain_slow = learn(&sample, 2, &Config { root_solve: false, prefix_merge: false, max_size: 5, ..base }).unwrap();
                let tag = format!("{target} count {count} len {len} flip {flip}");
                assert_eq!(merged.errors, plain.errors, "{tag}: {:?} vs {:?}", merged.formula, plain.formula);
                assert_eq!(merged_slow.errors, plain_slow.errors, "{tag} (stored)");
                if plain.errors == 0 {
                    assert_eq!(merged.size, plain.size, "{tag}");
                }
            }
        }
    }
}
