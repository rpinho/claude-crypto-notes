#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p results
{
  lean --version
  lake --version
  echo '$ lake build'
  lake build
  echo 'Checking each source with warnings treated as errors'
  for source in Tower/Model.lean Tower/Invariants.lean Tower/Audit.lean Tower/Safety.lean Tower/Examples.lean Tower.lean; do
    echo "$source"
    lake env lean -DwarningAsError=true "$source"
  done
  if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide)([^[:alnum:]_]|$)' Tower.lean Tower/*.lean Verify.lean; then
    exit 1
  fi
  echo 'Source scan passed'
  echo '$ lake env lean -DwarningAsError=true Verify.lean'
  report="$(lake env lean -DwarningAsError=true Verify.lean)" || { echo "$report"; exit 1; }
  echo "$report"
  expected=$(grep -hE '(^| )theorem ' Tower/*.lean | wc -l)
  echo "$report" | awk -v expected="$expected" '
    /^.Tower[.]/ {
      n++
      if (/does not depend on any axioms$/) next
      if (!/depends on axioms: \[.*\]$/) exit 1
      sub(/^.*depends on axioms: \[/, "")
      sub(/\]$/, "")
      k=split($0, names, ", ")
      for (i=1; i<=k; i++)
        if (names[i] !~ /^(propext|Classical[.]choice|Quot[.]sound)$/) exit 1
    }
    END {
      if (n != expected || n == 0) exit 1
      print "Checked " n " theorem reports"
    }'
  echo 'PASS'
} 2>&1 | tee results/verify.log
