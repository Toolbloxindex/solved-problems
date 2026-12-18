set -eu
jobs=()
for i in {1..9}
do
    "$1/census" "$i" > "$1/scan$i" &
    jobs+=("$!")
done
for pid in "${jobs[@]}"
do
    wait "$pid"
done
tail -n1 -q "$1"/scan? | python3 -c '
import sys
rows=[list(map(int,l.split()[1::2])) for l in sys.stdin]
assert [r[0] for r in rows]==list(range(1,10))
counts=list(map(sum,zip(*rows)))
assert counts[1:]==[34658543,13864078,1104726,14482],counts
print("Nine row census, encodings, neighborhood filter, label filter, distinct hash values",*counts[1:])
'
