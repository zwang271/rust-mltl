//! Line protocol over stdin/stdout so other languages (the RL experiments in
//! MLTL_Inference/rl) can use the verified evaluator and formula progression.
//!
//!   atoms NAME...        name atoms 0, 1, ... in order          -> ok
//!   load ID FORMULA      store a formula (names as above)       -> ok TEXT
//!   eval ID TRACE        verified bottom-up evaluation          -> 1 | 0
//!   start ID             progression state := the formula       -> ok
//!   step ID STATE        progress the state by one step         -> T | F | ? SIZE
//!
//! TRACE is comma-separated steps of 0/1 characters (character k = atom k),
//! as in the dataset files; STATE is one such step. `step` uses
//! `mltl::progress` (verified progression with simplification): T or F is a
//! final verdict for every continuation, ? gives the size of the remaining
//! obligation.
//!
//! cargo run --release -p mltl-learn --example oracle
use std::collections::{HashMap, HashSet};
use std::io::{self, BufRead, Write};

use mltl::{Context, Formula, Mltl};

fn state(s: &str) -> HashSet<usize> {
    s.bytes().enumerate().filter(|(_, b)| *b == b'1').map(|(k, _)| k).collect()
}

fn size(f: &Formula) -> usize {
    match f {
        Mltl::True | Mltl::False | Mltl::Prop(_) => 1,
        Mltl::Not(a) | Mltl::Future(_, _, a) | Mltl::Global(_, _, a) => 1 + size(a),
        Mltl::And(a, b) | Mltl::Or(a, b) | Mltl::Until(a, _, _, b) | Mltl::Release(a, _, _, b) => 1 + size(a) + size(b),
    }
}

fn main() {
    let mut cx = Context::new();
    let mut formulas: HashMap<String, Formula> = HashMap::new();
    let mut states: HashMap<String, Formula> = HashMap::new();
    let stdin = io::stdin();
    let mut out = io::BufWriter::new(io::stdout());
    for line in stdin.lock().lines() {
        let line = line.expect("stdin");
        let mut parts = line.trim().splitn(3, ' ');
        let cmd = parts.next().unwrap_or("");
        let id = parts.next().unwrap_or("").to_string();
        let rest = parts.next().unwrap_or("");
        let reply = match cmd {
            "atoms" => {
                let names = format!("{id} {rest}");
                let names: Vec<&str> = names.split_whitespace().collect();
                match cx.parse_formula(&names.join(" & ")) {
                    Ok(_) => "ok".to_string(),
                    Err(e) => format!("err {e}"),
                }
            }
            "load" => match cx.parse_formula(rest) {
                Ok(p) => {
                    let f = p.into_formula();
                    let r = format!("ok {}", cx.display(&f));
                    formulas.insert(id, f);
                    r
                }
                Err(e) => format!("err {e}"),
            },
            "eval" => match formulas.get(&id) {
                Some(f) => {
                    let t: Vec<HashSet<usize>> = rest.split(',').filter(|s| !s.is_empty()).map(state).collect();
                    if mltl::eval(f, &t) { "1" } else { "0" }.to_string()
                }
                None => "err unknown formula".to_string(),
            },
            "start" => match formulas.get(&id) {
                Some(f) => {
                    states.insert(id, mltl::mltl_core::mltl::clone_mltl(f));
                    "ok".to_string()
                }
                None => "err unknown formula".to_string(),
            },
            "step" => match states.get_mut(&id) {
                Some(f) => {
                    *f = mltl::progress(f, &[state(rest)]);
                    match f {
                        Mltl::True => "T".to_string(),
                        Mltl::False => "F".to_string(),
                        _ => format!("? {}", size(f)),
                    }
                }
                None => "err not started".to_string(),
            },
            _ => format!("err unknown command {cmd}"),
        };
        writeln!(out, "{reply}").expect("stdout");
        out.flush().expect("stdout");
    }
}
