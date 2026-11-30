#!/bin/bash
# Clean compile of the BB74 proofs against a busycoq checkout, in dependency order,
# then the probe.   BUSYCOQ=/path/to/busycoq/verify ./compile_clean.sh
# COQC may be set to a specific coqc executable.  The logical path of this directory is TM74.
COQC=${COQC:-coqc}
if [ -z "$BUSYCOQ" ]; then
  echo "set BUSYCOQ to the verify/ directory of a busycoq checkout" >&2
  exit 2
fi
set -e
for f in BB74 Individual74 BB74_rules BB74_start BB74_run BB74_score; do
  echo "== $f.v =="
  start=$(date +%s)
  "$COQC" -Q "$BUSYCOQ" BusyCoq -Q . TM74 "$f.v"
  echo "   ok, $(( $(date +%s) - start )) s"
done
echo "COMPILE DONE"
"$COQC" -Q "$BUSYCOQ" BusyCoq -Q . TM74 probe.v > probe.log
echo "probe: $(grep -c 'Closed under the global context' probe.log) of 11 theorems closed under the global context"
if grep -q 'Axioms' probe.log; then echo "PROBLEM: axioms present"; else echo "no axioms"; fi
