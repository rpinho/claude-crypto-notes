#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p results

run() {
  echo "+ $*"
  "$@"
}

verify() {
  run lake --version
  run lake env lean --version
  run lake build
  for file in HotStuff/*.lean HotStuff.lean Audit.lean; do
    run lake env lean -DwarningAsError=true "$file"
  done
  run lake env leanchecker
  run lake env leanchecker --verbose HotStuff
  echo "PASS — build, warning checks, axiom audit and kernel replay"
}

verify 2>&1 | tee results/verify.log
