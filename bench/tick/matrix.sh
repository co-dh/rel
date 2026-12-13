#!/bin/sh
# usage: matrix.sh [root]   (root: /data/tmp/rel-tick-bench, holding 1e7/ and 1e8/ as export.sh and the load leave them)
# Every REL-TICK-BENCH cell, one at a time (run.sh and q each hold /data/tmp/bench.lock): rel per query at 1e7 cold/hot
# x 1/10 threads, at 1e8 cold/hot x 10 and hot x 1; q (in-memory, so cold = hot) at 1 and 10 threads. Appends one line
# per cell to <root>/cells.txt: size query mode threads rc (124 = past TICK_TIMEOUT) TICK lines, peak RSS, profile.
set -u
W=$(cd "$(dirname "$0")/../.." && pwd)
R=${1:-/data/tmp/rel-tick-bench}
O=$R/cells.txt
export TICK_TIMEOUT=${TICK_TIMEOUT:-300}
cell() {
  [ -f "$O" ] && grep -q "^$1 $2 $3 $4 " "$O" && return 0   # a rerun resumes: a cell already in cells.txt is kept
  if sh "$W/bench/tick/run.sh" "$R/$1" $2 $3 $4 > /dev/null; then rc=0; else rc=$?; fi
  L=/data/tmp/job/tick-$1-$2-$3-$4.log
  echo "$1 $2 $3 $4 rc=$rc $(grep -e '^TICK ' -e 'error' -e 'peak RSS' -e 'profile in' "$L" | sed 's/ (largest sampled.*//' | tr '\n' ' ')" >> "$O"
}
qcell() {
  [ -f "$O" ] && grep -q "^$1 q - $2 " "$O" && return 0
  if flock -x /data/tmp/bench.lock prlimit --as=24000000000 taskset -c $3 q "$W/bench/tick/tick.q" "$R/$1" -s $2 > "$R/q-$1-$2.txt" 2>&1; then rc=0; else rc=$?; fi
  echo "$1 q - $2 rc=$rc $(grep -e TIME -e CHECK "$R/q-$1-$2.txt" | tr '\n' ' ')" >> "$O"
}
for D in 1e7 1e8; do
  qcell $D 0 2
  qcell $D 10 0-23
done
# last runs past TICK_TIMEOUT at 1e7 (asc::lex_ranks), so it gets one cell per size
for D in 1e7 1e8; do cell $D last cold 10; done
for Q in proj where notional bysym distinct join check; do
  for M in cold hot; do cell 1e7 $Q $M 10; cell 1e7 $Q $M 1; done
done
for Q in proj where notional bysym distinct join check; do
  cell 1e8 $Q cold 10; cell 1e8 $Q hot 10; cell 1e8 $Q hot 1
done
