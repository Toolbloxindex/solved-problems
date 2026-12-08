#!/bin/sh
set -eu
mkdir -p .scratch
"${PYTHON:-python3}" -I -B code/period_recurrence.py 19 31 37 > .scratch/period-integer.txt
"${PYTHON:-python3}" -I -B code/period_recurrence.py --affine49 > .scratch/period-square.txt
"${GAP:-gap}" -q -b --quitonbreak code/period_exceptional.g -c 'Print("GAP ", GAPInfo.Version, "\n"); for c in [[19,7],[19,11],[31,5],[31,37],[37,11],[37,47],[37,73],[49,2],[49,19],[49,31],[49,79]] do if AuditTracePairs(c[1],c[2])<>0 then Error("survivor"); fi; od; QUIT_GAP(0);' > .scratch/period-fields.txt
"${PYTHON:-python3}" -I -B code/verify_stage2.py --integer .scratch/period-integer.txt --square .scratch/period-square.txt --fields .scratch/period-fields.txt > .scratch/period-verification.txt
for part in integer square fields verification; do
  diff -u "data/stage2-$part.txt" ".scratch/period-$part.txt"
done
