"""Independently verify basicness, shortest length, and output a shortest word.
Usage: python3 -I -B code/stage4_witness.py N T K alphabet.ids
"""
import sys
from collections import deque, Counter
from pathlib import Path

n, threshold, size = map(int, sys.argv[1:4])
ids = tuple(map(int, Path(sys.argv[4]).read_text().split()))
assert len(set(ids)) == len(ids) == size
assert all(0 <= i < n**n and i != sum(j*n**j for j in range(n)) for i in ids)
letters = {i: tuple(i//n**j % n for j in range(n)) for i in ids}
full = tuple(range(n))
queue = deque([full])
word = {full: ()}
while queue:
    s = queue.popleft()
    if len(s) == 1:
        break
    for i, f in letters.items():
        t = tuple(sorted({f[j] for j in s}))
        if t not in word:
            word[t] = word[s] + (i,)
            queue.append(t)
assert len(s) == 1 and len(word[s]) == threshold
print(f"n={n} size={size} threshold={threshold} target={s[0]} support={len(set(word[s]))}")
print("word", *word[s])
print("ranks", *sorted(Counter(len(set(f)) for f in letters.values()).items()))
