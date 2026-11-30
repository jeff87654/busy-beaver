#!/usr/bin/bash
# Clean compile of the FGH statements of the multi-symbol entries against a busycoq checkout (commit bd2e36f),
# then the probes.   BUSYCOQ=/path/to/busycoq/verify ./compile_clean.sh
# Builds the entry directories it loads (BB34/verify, BB43/verify, BB44/verify_44b, BB54/verify_54l, BB35/verify, BB73/verify,
# BB74/verify, BB83/verify) if their .vo files are missing.  Logical root BB8 here (Ord.v is a copy of BB31/verify/multifile/Ord.v).
COQC=${COQC:-coqc}
if [ -z "$BUSYCOQ" ]; then
  echo "set BUSYCOQ to the verify/ directory of a busycoq checkout" >&2
  exit 2
fi
set -e
bash ./share_check.sh
run() { echo "== $1 =="; start=$(date +%s); shift; "$COQC" -Q "$BUSYCOQ" BusyCoq "$@"; echo "   ok, $(( $(date +%s) - start )) s"; }
run Ord.v -Q . BB8 Ord.v
run KnuthFGH.v -Q . BB8 KnuthFGH.v
run FGH_Fk.v -Q . BB8 FGH_Fk.v
if [ ! -f ../BB34/verify/BB34_score.vo ]; then (cd ../BB34/verify && bash ./compile_clean.sh); fi
run FGH_BB34.v -Q . BB8 -Q ../BB34/verify TM34 FGH_BB34.v
if [ ! -f ../BB43/verify/BB43_score.vo ]; then (cd ../BB43/verify && bash ./compile_clean.sh); fi
run FGH_BB43.v -Q . BB8 -Q ../BB43/verify TM43 FGH_BB43.v
if [ ! -f ../BB44/verify_44b/BB44B_cmp.vo ]; then (cd ../BB44/verify_44b && bash ./compile_clean.sh); fi
run FGH_BB44.v -Q . BB8 -Q ../BB44/verify_44b Local FGH_BB44.v
if [ ! -f ../BB54/verify_54l/BB54_bound.vo ]; then (cd ../BB54/verify_54l && bash ./compile_clean.sh); fi
run FGH_BB54.v -Q . BB8 -Q ../BB54/verify_54l Local FGH_BB54.v
if [ ! -f ../BB35/verify/BB35_score.vo ]; then (cd ../BB35/verify && bash ./compile_clean.sh); fi
run FGH_BB35.v -Q . BB8 -Q ../BB35/verify TM35 FGH_BB35.v
if [ ! -f ../BB73/verify/BB73_score.vo ]; then (cd ../BB73/verify && bash ./compile_clean.sh); fi
run FGH_BB73.v -Q . BB8 -Q ../BB73/verify TM73 FGH_BB73.v
if [ ! -f ../BB74/verify/BB74_score.vo ]; then (cd ../BB74/verify && bash ./compile_clean.sh); fi
run FGH_BB74.v -Q . BB8 -Q ../BB74/verify TM74 FGH_BB74.v
if [ ! -f ../BB83/verify/BB83_score.vo ]; then (cd ../BB83/verify && bash ./compile_clean.sh); fi
run FGH_BB83.v -Q . BB8 -Q ../BB83/verify TM83 FGH_BB83.v
echo "COMPILE DONE"
: > probe.log
"$COQC" -Q "$BUSYCOQ" BusyCoq -Q . BB8 -Q ../BB34/verify TM34 probe34.v >> probe.log
"$COQC" -Q "$BUSYCOQ" BusyCoq -Q . BB8 -Q ../BB43/verify TM43 probe43.v >> probe.log
"$COQC" -Q "$BUSYCOQ" BusyCoq -Q . BB8 -Q ../BB44/verify_44b Local probe44.v >> probe.log
"$COQC" -Q "$BUSYCOQ" BusyCoq -Q . BB8 -Q ../BB54/verify_54l Local probe54.v >> probe.log
"$COQC" -Q "$BUSYCOQ" BusyCoq -Q . BB8 probe_fk.v >> probe.log
"$COQC" -Q "$BUSYCOQ" BusyCoq -Q . BB8 -Q ../BB35/verify TM35 probe35.v >> probe.log
"$COQC" -Q "$BUSYCOQ" BusyCoq -Q . BB8 -Q ../BB73/verify TM73 probe73.v >> probe.log
"$COQC" -Q "$BUSYCOQ" BusyCoq -Q . BB8 -Q ../BB74/verify TM74 probe74.v >> probe.log
"$COQC" -Q "$BUSYCOQ" BusyCoq -Q . BB8 -Q ../BB83/verify TM83 probe83.v >> probe.log
echo "probe: $(grep -c 'Closed under the global context' probe.log) of 18 theorems closed under the global context"
