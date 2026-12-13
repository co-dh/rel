#!/bin/sh
# usage: run.sh <data dir> <query> <cold|hot> <threads>
# One REL-TICK-BENCH cell: Bench/TickRun.lean elaborated by lean with lake's --setup (the precompiled dynlibs load),
# in <data dir> (the programs' paths are relative), under cap (perf profile, memory cap) and /data/tmp/bench.lock held
# exclusive. cold: the input tables evicted from the page cache, one run; hot: three runs on cached files; once: one run
# (the load).
# A cell past TICK_TIMEOUT seconds (600) is killed inside cap, so its profile is whole. Prints the TICK lines; the cap log is /data/tmp/job/tick-<size>-<query>-<mode>-<threads>.log.
set -eu
W=$(cd "$(dirname "$0")/../.." && pwd)
D=$1 Q=$2 M=$3 T=$4
P=$W/.lake/packages
LEAN_PATH=$P/Cli/.lake/build/lib/lean:$P/batteries/.lake/build/lib/lean:$P/Qq/.lake/build/lib/lean:$P/aesop/.lake/build/lib/lean:$P/proofwidgets/.lake/build/lib/lean:$P/importGraph/.lake/build/lib/lean:$P/LeanSearchClient/.lake/build/lib/lean:$P/plausible/.lake/build/lib/lean:$P/mathlib/.lake/build/lib/lean:$W/.lake/build/lib/lean
LEAN=$(cd "$W" && elan which lean)
case $M in cold|once) reps=1 ;; hot) reps=3 ;; *) echo "mode $M: cold, hot or once" >&2; exit 2 ;; esac
cpus=0-23
[ "$T" = 1 ] && cpus=2
job=tick-$(basename "$D")-$Q-$M-$T
cd "$D"
mkdir -p out
exec 9>/data/tmp/bench.lock
flock -x 9
[ "$M" = cold ] && /data/tmp/KBENCH/evict.sh tick/* ref/* > /dev/null
CAP_JOB=$job CAP_MEM_MB=${CAP_MEM_MB:-24000} LEAN_PATH=$LEAN_PATH TICK_Q=$Q TICK_REPS=$reps QLEAN_THREADS=$T \
  /home/dh/.local/bin/cap taskset -c $cpus timeout ${TICK_TIMEOUT:-600} "$LEAN" "$W/Bench/TickRun.lean" --setup "$W/.lake/build/ir/Bench/TickRun.setup.json"
grep '^TICK ' /data/tmp/job/$job.log
