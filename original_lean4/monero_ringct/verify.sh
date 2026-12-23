#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p results

run() {
  printf '\n$ %s\n' "$*"
  "$@"
}

{
  run lean --version
  run lake build
  for source in RingCT/Group.lean RingCT/Balance.lean RingCT/Linkability.lean \
                RingCT/Examples.lean RingCT.lean Audit.lean; do
    run lake env lean -DwarningAsError=true "$source"
  done
  run lake env leanchecker --verbose RingCT
  if [[ "${1:-}" == "--fresh" ]]; then
    run lake env leanchecker --fresh --verbose RingCT
  fi
  printf '\nPASS  All Lean checks, axiom audit and kernel replay succeeded.\n'
} 2>&1 | tee results/verify.log
