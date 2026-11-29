#!/bin/bash
# usage: runcert.sh PIECE_DIR OUT_TSV [PAR=4]   (run on the build host inside the project dir)
# one `lake env lean` per piece file, PAR at a time, nice 19, timeout 3600, /usr/bin/time -v.
export PATH=$HOME/.elan/bin:$PATH
export LEAN_NUM_THREADS=1
DIR=$1; OUT=$2; PAR=${3:-4}
LOG=$(dirname "$OUT")/$(basename "$OUT" .tsv).logs
mkdir -p "$LOG"
runone() {
  f=$1; b=$(basename "$f" .lean); LOG=$2
  /usr/bin/time -v -o "$LOG/$b.time" nice -n 19 timeout 3600 lake env lean "$f" > "$LOG/$b.out" 2>&1
  echo "exit $?" >> "$LOG/$b.time"
}
export -f runone
ls "$DIR"/*.lean | xargs -P "$PAR" -I{} bash -c "runone {} $LOG"
printf 'piece\texit\tuser_s\tsys_s\twall\tmax_rss_kb\n' > "$OUT"
for t in "$LOG"/*.time; do
  b=$(basename "$t" .time)
  u=$(grep 'User time' "$t" | awk '{print $NF}'); s=$(grep 'System time' "$t" | awk '{print $NF}')
  w=$(grep 'Elapsed' "$t" | awk '{print $NF}'); r=$(grep 'Maximum resident' "$t" | awk '{print $NF}')
  e=$(grep '^exit' "$t" | awk '{print $2}')
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$b" "$e" "$u" "$s" "$w" "$r" >> "$OUT"
done
echo DONE
