//! Learn on MLTL_Inference benchmark folders and report test accuracy.
//!
//! cargo run --release -p mltl-learn --example bench -- [--max-size N]
//!     [--max-bound N] [--max-formulas N] [--time-limit SECONDS]
//!     [--no-complen-cap] [--no-prefix-merge] [--coarse N] [--ops not,and,or,F,G,U,R] DIR...
//!
//! Each DIR holds pos_train.txt, neg_train.txt, pos_test.txt, neg_test.txt
//! and dataset_stats.json (its `formula_scaled` is the formula the labels
//! came from; we also report how many labels it gets wrong under the
//! verified evaluator). An optional atoms.txt names the atoms.
use std::collections::HashSet;
use std::fs;
use std::path::Path;

use mltl_learn::data::read_compact;
use mltl_learn::search::{check, learn, Config, Ops, Sample};

type T = Vec<HashSet<usize>>;

fn read(dir: &Path, name: &str) -> (Vec<T>, usize) {
    let p = dir.join(name);
    let text = fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    read_compact(&text).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

fn target(dir: &Path) -> Option<String> {
    let text = fs::read_to_string(dir.join("dataset_stats.json")).ok()?;
    let key = "\"formula_scaled\": \"";
    let i = text.find(key)? + key.len();
    let j = text[i..].find('"')?;
    Some(text[i..i + j].to_string())
}

fn sample<'a>(pos: &'a [T], neg: &'a [T]) -> Sample<'a> {
    Sample { pos: pos.iter().map(|t| t.as_slice()).collect(), neg: neg.iter().map(|t| t.as_slice()).collect() }
}

fn main() {
    let mut cfg = Config::default();
    let mut dirs = Vec::new();
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        if a == "--ops" {
            let list = args.next().expect("operator list after --ops");
            let has = |o: &str| list.split(',').any(|x| x == o);
            cfg.ops = Ops {
                not: has("not"),
                and: has("and"),
                or: has("or"),
                future: has("F"),
                global: has("G"),
                until: has("U"),
                release: has("R"),
            };
            continue;
        }
        if a == "--no-prefix-merge" {
            cfg.prefix_merge = false;
            continue;
        }
        if a == "--no-complen-cap" {
            cfg.complen_cap = false;
            continue;
        }
        let mut num = || args.next().and_then(|v| v.parse::<usize>().ok()).expect("number after flag");
        match a.as_str() {
            "--max-size" => cfg.max_size = num(),
            "--max-bound" => cfg.max_bound = Some(num()),
            "--max-formulas" => cfg.max_formulas = num(),
            "--time-limit" => cfg.time_limit = Some(num() as f64),
            "--coarse" => cfg.coarse = num(),
            _ => dirs.push(a),
        }
    }
    println!("benchmark\ttarget\ttarget_label_errors\tlearned\tsize\ttrain_errors\ttest_acc\tseconds\tkept\tbuilt\tnote\tkept_by_size");
    for d in &dirs {
        let dir = Path::new(d);
        let (pt, a1) = read(dir, "pos_train.txt");
        let (nt, a2) = read(dir, "neg_train.txt");
        let (pe, _) = read(dir, "pos_test.txt");
        let (ne, _) = read(dir, "neg_test.txt");
        let atoms = a1.max(a2);
        let train = sample(&pt, &nt);
        let test = sample(&pe, &ne);
        let mut cx = mltl::Context::new();
        // Optional atom names (line k = atom k), e.g. from MLTL_Inference/rl.
        if let Ok(names) = fs::read_to_string(dir.join("atoms.txt")) {
            let names: Vec<&str> = names.lines().map(str::trim).filter(|l| !l.is_empty()).collect();
            cx.parse_formula(&names.join(" & ")).expect("atom names parse as a formula");
        }
        let (tname, terr) = match target(dir) {
            Some(t) => match cx.parse_formula(&t) {
                Ok(f) => {
                    let f = f.into_formula();
                    (t, format!("{}", check(&f, &train) + check(&f, &test)))
                }
                Err(_) => (t, "unparsed".into()),
            },
            None => ("?".into(), "-".into()),
        };
        let name = dir.file_name().map_or(d.clone(), |n| n.to_string_lossy().into_owned());
        match learn(&train, atoms, &cfg) {
            Ok(o) => {
                let ntest = test.pos.len() + test.neg.len();
                let acc = 1.0 - check(&o.formula, &test) as f64 / ntest as f64;
                let kept: usize = o.stats.kept_by_size.iter().sum();
                println!(
                    "{name}\t{tname}\t{terr}\t{}\t{}\t{}\t{acc:.3}\t{:.2}\t{kept}\t{}\t{}\t{:?}",
                    cx.display(&o.formula),
                    o.size,
                    o.errors,
                    o.stats.seconds,
                    o.stats.built,
                    o.stats.stopped.clone().unwrap_or_default(),
                    o.stats.kept_by_size
                );
            }
            Err(e) => println!("{name}\t{tname}\t{terr}\tERROR {e}"),
        }
    }
}
