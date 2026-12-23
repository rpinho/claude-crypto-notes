#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p results
{
  lean --version
  lake --version
  echo '$ lake build'
  lake build
  echo '$ lake env leanchecker -v Casper'
  lake env leanchecker -v Casper
  echo '$ lake env lean Verify.lean'
  lake env lean Verify.lean
  if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|sorryAx|native_decide)([^[:alnum:]_]|$)' Casper.lean Casper/*.lean Verify.lean; then
    echo "Forbidden declaration or proof shortcut found"
    exit 1
  fi
  echo "Lean source scan passed."
} 2>&1 | tee results/verify.log
awk '
  /depends on axioms: / {
    count++
    sub(/^.*depends on axioms: \[/, "")
    sub(/\]$/, "")
    n = split($0, names, ", ")
    for (i = 1; i <= n; i++)
      if (names[i] !~ /^(propext|Classical\.choice|Quot\.sound)$/) exit 1
  }
  /does not depend on any axioms/ { count++ }
  END { if (count != expected) exit 1 }
' expected="$(grep -c '^#print axioms ' Verify.lean)" results/verify.log
echo "All theorem axiom checks passed." | tee -a results/verify.log
