//! MLTL syntax, semantics and properties, ported from AFP `Mission_Time_LTL`.
//!
//! Formulas are [`mltl::Mltl`] values. To get them from text, and to print
//! them, use the verified parser in `mltl-parse` (or the `mltl` front-door
//! crate, which also wraps the executable `convert_nnf` and `convert_bnf`
//! of [`properties`]):
//!
//! ```text
//! let mut cx = mltl::Context::new();
//! let f = cx.parse_formula("!(p U[0,3] q)")?;
//! assert_eq!(cx.display(&mltl::nnf(&f)).to_string(), "!p R[0,3] !q");
//! ```
// A plain `cargo build` erases proof code, so proof-only imports, parameters
// and fields look unused. Verus runs (`cfg(verus_only)`) still report them.
#![cfg_attr(not(verus_only), allow(unused_imports, unused_variables, dead_code,
    while_true, non_shorthand_field_patterns))]
pub mod mltl;
pub mod properties;
pub mod properties_extended;
pub mod parse_tree;
pub mod trace;

// The main executable entry points, so users need not know the module layout.
pub use mltl::{Mltl, clone_mltl, eq_mltl};
pub use properties::{convert_nnf, convert_bnf};
