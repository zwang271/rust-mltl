//! Early-warning specs from RL episodes (first case study, 2026-11-08).
//!
//! A slippery 7x7 gridworld: start top-left, goal bottom-right, a wall of
//! lava across row 3 with one gap. Actions slip to a random direction with
//! probability `slip`. Reaching the goal is success; lava or running out of
//! time is failure. A tabular Q-learning agent trains with decaying
//! exploration, so its episodes range from random to competent.
//!
//! Learning task: from the first `prefix` steps of an episode (only
//! episodes still running after them), predict whether it will succeed.
//! Atoms describe behaviour, not the outcome:
//!   near_lava  - next to a lava cell
//!   progress   - this step got closer to the goal
//!   bumped     - this step didn't move (wall or edge)
//!   crossed    - below the lava wall
//!
//! cargo run --release -p mltl-learn --example gridworld -- [--prefix K]
//!     [--episodes N] [--slip P%] [--seed S] [--max-size N] [--time-limit S]
use std::collections::HashSet;

use mltl_learn::search::{check, learn, Config, Sample};

const W: i32 = 7;
const GOAL: (i32, i32) = (6, 6);
const GAP: i32 = 5;
const HORIZON: usize = 40;
const ATOMS: [&str; 4] = ["near_lava", "progress", "bumped", "crossed"];

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn unit(&mut self) -> f64 {
        (self.next() >> 11) as f64 / (1u64 << 53) as f64
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn lava(r: i32, c: i32) -> bool {
    r == 3 && c != GAP
}

fn near_lava(r: i32, c: i32) -> bool {
    [(0, 1), (0, -1), (1, 0), (-1, 0)].iter().any(|(dr, dc)| lava(r + dr, c + dc))
}

fn dist(r: i32, c: i32) -> i32 {
    (GOAL.0 - r).abs() + (GOAL.1 - c).abs()
}

#[derive(PartialEq)]
enum End {
    Goal,
    Lava,
    Timeout,
}

/// One episode: per-step atom sets (step 0 = start) and how it ended.
fn episode(q: &mut [[f64; 4]], eps: f64, slip: f64, learn_q: bool, rng: &mut Rng) -> (Vec<HashSet<usize>>, End, usize) {
    let (mut r, mut c) = (0i32, 0i32);
    let mut steps = vec![HashSet::new()];
    for t in 0..HORIZON {
        let s = (r * W + c) as usize;
        let mut a = if rng.unit() < eps {
            rng.below(4)
        } else {
            (0..4).max_by(|&x, &y| q[s][x].partial_cmp(&q[s][y]).unwrap()).unwrap()
        };
        if rng.unit() < slip {
            a = rng.below(4);
        }
        let (dr, dc) = [(0, 1), (0, -1), (1, 0), (-1, 0)][a];
        let (nr, nc) = ((r + dr).clamp(0, W - 1), (c + dc).clamp(0, W - 1));
        let (reward, end) = if lava(nr, nc) {
            (-1.0, Some(End::Lava))
        } else if (nr, nc) == GOAL {
            (1.0, Some(End::Goal))
        } else {
            (-0.01, None)
        };
        if learn_q {
            let ns = (nr * W + nc) as usize;
            let future = if end.is_some() { 0.0 } else { q[ns].iter().cloned().fold(f64::MIN, f64::max) };
            q[s][a] += 0.3 * (reward + 0.95 * future - q[s][a]);
        }
        let mut st = HashSet::new();
        if near_lava(nr, nc) {
            st.insert(0);
        }
        if dist(nr, nc) < dist(r, c) {
            st.insert(1);
        }
        if (nr, nc) == (r, c) {
            st.insert(2);
        }
        if nr > 3 {
            st.insert(3);
        }
        steps.push(st);
        (r, c) = (nr, nc);
        if let Some(e) = end {
            return (steps, e, t + 1);
        }
    }
    (steps, End::Timeout, HORIZON)
}

fn refs(v: &[Vec<HashSet<usize>>]) -> Vec<&[HashSet<usize>]> {
    v.iter().map(|t| t.as_slice()).collect()
}

fn main() {
    let mut prefix = 8usize;
    let mut episodes = 3000usize;
    let mut slip = 0.2f64;
    let mut seed = 1u64;
    let mut cfg = Config { max_size: 6, time_limit: Some(120.0), ..Config::default() };
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        let v: f64 = args.next().and_then(|v| v.parse().ok()).expect("number after flag");
        match a.as_str() {
            "--prefix" => prefix = v as usize,
            "--episodes" => episodes = v as usize,
            "--slip" => slip = v / 100.0,
            "--seed" => seed = v as u64,
            "--max-size" => cfg.max_size = v as usize,
            "--time-limit" => cfg.time_limit = Some(v),
            _ => panic!("unknown flag {a}"),
        }
    }
    let mut rng = Rng(0x2545_f491_4f6c_dd1d ^ seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let mut q = vec![[0.0f64; 4]; (W * W) as usize];
    let (mut pos, mut neg) = (Vec::new(), Vec::new());
    let (mut ended_early, mut wins) = (0, 0);
    for k in 0..episodes {
        let eps = (1.0 - k as f64 / (0.7 * episodes as f64)).max(0.05);
        let (steps, end, len) = episode(&mut q, eps, slip, true, &mut rng);
        if end == End::Goal {
            wins += 1;
        }
        if len < prefix {
            ended_early += 1;
            continue;
        }
        let t = steps[..prefix].to_vec();
        if end == End::Goal { pos.push(t) } else { neg.push(t) }
    }
    println!(
        "{episodes} episodes, {wins} reached the goal; {ended_early} ended within the first {prefix} steps (dropped); \
         dataset: {} success, {} failure",
        pos.len(),
        neg.len()
    );
    // Alternate split: even-indexed episodes train, odd test.
    let split = |v: &[Vec<HashSet<usize>>], par: usize| -> Vec<Vec<HashSet<usize>>> {
        v.iter().enumerate().filter(|(i, _)| i % 2 == par).map(|(_, t)| t.clone()).collect()
    };
    let (ptr, pte, ntr, nte) = (split(&pos, 0), split(&pos, 1), split(&neg, 0), split(&neg, 1));
    let train = Sample { pos: refs(&ptr), neg: refs(&ntr) };
    let test = Sample { pos: refs(&pte), neg: refs(&nte) };
    let ntest = pte.len() + nte.len();
    let majority = pte.len().max(nte.len()) as f64 / ntest as f64;

    let mut cx = mltl::Context::new();
    // Number the atom names 0..3 in order, so formulas print with names.
    cx.parse_formula(&ATOMS.join(" & ")).expect("atom names parse");
    let out = learn(&train, ATOMS.len(), &cfg).expect("search");
    let ntrain = ptr.len() + ntr.len();
    println!(
        "learned: {}\n  size {}, train accuracy {:.3} ({} errors / {}), test accuracy {:.3}, majority-class baseline {:.3}\n  {:.1} s, {}",
        cx.display(&out.formula),
        out.size,
        1.0 - out.errors as f64 / ntrain as f64,
        out.errors,
        ntrain,
        1.0 - check(&out.formula, &test) as f64 / ntest as f64,
        majority,
        out.stats.seconds,
        out.stats.stopped.as_deref().unwrap_or("search complete")
    );
}
