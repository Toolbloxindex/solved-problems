#!/bin/sh
set -eu
mkdir -p .replay
sha256sum -c SHA256SUMS
gap_command=${GAP:-gap}
python_command=${PYTHON:-python3}
for check in wreath-base wreath-sylow wreath-s3 redteam-1; do
    nice -n 10 "$gap_command" -q -b -T "code/$check.g" > ".replay/$check.gap.log"
done
nice -n 10 "$python_command" -I -B code/wreath.py .replay/wreath-base.gap.log > .replay/wreath.log
diff -u data/wreath.log .replay/wreath.log
sed -n '/^TRACE /p' .replay/wreath-sylow.gap.log > .replay/sylow.stable
diff -u data/wreath-sylow.gap.log .replay/sylow.stable
sed -n '/^SmallGroup(216) ID:/,$p' .replay/redteam-1.gap.log > .replay/redteam.stable
diff -u data/redteam-1.gap.log .replay/redteam.stable
cut -f 1-4 data/wreath-s3.gap.log > .replay/s3-expected.stable
sed -n '/^TRACE /p' .replay/wreath-s3.gap.log | cut -f 1-4 > .replay/s3-actual.stable
diff -u .replay/s3-expected.stable .replay/s3-actual.stable
printf '%s\n' 'All witness replays passed.'
