//! Learning MLTL formulas from positive and negative traces.
//!
//! - [`search`]: bottom-up enumeration with observational equivalence over
//!   [`sig`] signatures; [`search::learn`] rechecks its answer with the
//!   verified evaluator. Plain Rust.
//! - [`monotone`]: verified monotonicity lemmas for skipping interval
//!   choices (not used by the search yet). Each temporal operator's truth
//!   changes in one direction when its interval grows or shrinks, and
//!   [`monotone::weaker_sound`] lifts that to whole formulas.
//! - [`data`]: reader for the MLTL_Inference benchmark trace files.
//! Agent context: agent-docs/modules/mltl-learn.md.
// A plain `cargo build` erases proof code, so proof-only imports, parameters
// and fields look unused. Verus runs (`cfg(verus_only)`) still report them.
#![cfg_attr(not(verus_only), allow(unused_imports, unused_variables, dead_code,
    while_true, non_shorthand_field_patterns))]
pub mod data;
pub mod monotone;
pub mod search;
pub mod sig;
