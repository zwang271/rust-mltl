//! Reading the MLTL_Inference benchmark format (`src/dataset/bench_*`):
//! one trace per line, steps separated by commas, each step a string of
//! `0`/`1` with character `k` the value of atom `pk`. Blank lines are
//! skipped (so an empty trace can't be written). Plain Rust, not verified.

use std::collections::HashSet;

/// Traces and the number of atoms (widest step).
pub fn read_compact(text: &str) -> Result<(Vec<Vec<HashSet<usize>>>, usize), String> {
    let mut traces = Vec::new();
    let mut atoms = 0;
    for (ln, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let mut trace = Vec::new();
        for (st, step) in line.split(',').enumerate() {
            let mut s = HashSet::new();
            for (k, ch) in step.trim().chars().enumerate() {
                match ch {
                    '1' => {
                        s.insert(k);
                    }
                    '0' => {}
                    _ => return Err(format!("line {}, step {}: unexpected {ch:?}", ln + 1, st + 1)),
                }
            }
            if step.trim().is_empty() {
                return Err(format!("line {}, step {}: empty step", ln + 1, st + 1));
            }
            atoms = atoms.max(step.trim().len());
            trace.push(s);
        }
        traces.push(trace);
    }
    Ok((traces, atoms))
}
