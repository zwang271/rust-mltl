//! Verified MLTL formula progression, ported from AFP
//! `Mission_Time_LTL_Formula_Progression` (`MLTL_Formula_Progression.thy`),
//! plus the simplified progression of the unpublished
//! `Formula_Progression_Extended.thy`.
//! Correspondence table: agent-docs/correspondence/formula-progression.md.
//!
//! # Example
//!
//! [`extended::prog`] rewrites a formula after each state of a trace into
//! what the rest of the trace must satisfy. Formulas and traces come from
//! the verified parser (via the `mltl` front-door crate):
//!
//! ```
//! use formula_progression::{formula_progression, prog};
//! use mltl_core::Mltl;
//!
//! let mut cx = mltl::Context::new();
//! let f = cx.parse_formula("G[0,3] p")?;
//!
//! // After a state where `p` holds, three more `p` steps are needed.
//! let t = cx.trace([["p"]])?;
//! assert_eq!(cx.display(&prog(&f, &t)).to_string(), "G[0,2] p");
//!
//! // After a state where `p` fails, the verdict is final: False.
//! let t = cx.trace([vec!["p"], vec![]])?;
//! assert!(matches!(prog(&f, &t), Mltl::False));
//!
//! // The AFP algorithm without simplification gives an equivalent but
//! // larger formula.
//! let g = formula_progression(&f, &cx.trace([["p"]])?);
//! assert_eq!(cx.display(&g).to_string(), "!(!true | F[0,2] !p)");
//! # Ok::<(), mltl::Error>(())
//! ```
// A plain `cargo build` erases proof code, so proof-only imports, parameters
// and fields look unused. Verus runs (`cfg(verus_only)`) still report them.
#![cfg_attr(not(verus_only), allow(unused_imports, unused_variables, dead_code,
    while_true, non_shorthand_field_patterns))]
pub mod algorithm;
pub mod correctness;
pub mod simp;
pub mod extended;

// The main executable entry points, so users need not know the module layout.
pub use extended::{prog, prog_owned};
pub use algorithm::formula_progression;
