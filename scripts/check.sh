#!/usr/bin/env bash
# Run every check: Verus proofs, plain build, tests, README links, and the
# trusted-base grep. Exits non-zero on the first failure.
#
#   scripts/check.sh            # reuse cargo's cache (cached crates print only "Finished")
#   scripts/check.sh --fresh    # fresh target directory: every crate prints its verified count
#   scripts/check.sh -p west    # extra arguments go to scripts/verify.sh
set -euo pipefail
cd "$(dirname "$0")/.."

if [ "${1:-}" = "--fresh" ]; then
  shift
  CARGO_TARGET_DIR="$(mktemp -d)"
  export CARGO_TARGET_DIR
  echo "check.sh: fresh target directory $CARGO_TARGET_DIR"
fi

echo "== Verus"
scripts/verify.sh "$@"

echo "== cargo build"
cargo build --workspace --all-targets

echo "== cargo test"
cargo test --workspace --release

echo "== README links"
python3 scripts/readme_links.py

echo "== trusted base"
# The only trusted items are the two recorded in
# agent-docs/verification/trusted-base.md (TB1, TB2).
# Line numbers are dropped so unrelated edits to solve.rs don't trip the check.
expected='src/mltl-sat/src/solve.rs:#[verifier::external_body]
src/mltl-sat/src/solve.rs:#[verifier::external_body]'
found="$(grep -rnE 'assume\(|admit\(|external_body|verifier::external|assume_specification|uninterp' src --include=*.rs || true)"
if [ "$(printf '%s\n' "$found" | sed -E 's/:[0-9]+:/:/' | sort)" != "$expected" ]; then
  echo "check.sh: trusted-base grep changed; expected:"
  echo "$expected"
  echo "found:"
  echo "$found"
  exit 1
fi
echo "$found"
echo "check.sh: all checks passed"
