#!/usr/bin/env python3
"""Check a written binary upcycle with rolling bit masks and a multiplicity table."""
from pathlib import Path
import sys


def check(order, path):
    symbols = path.read_text().strip()
    size = 1 << (order - 1)
    if len(symbols) != size or any(c not in "01*" for c in symbols):
        raise ValueError(f"{path}: invalid length or alphabet")
    bound = 1 << order
    mask = bound - 1
    counts = bytearray(bound)
    word, wildcard = 0, 0
    for i, c in enumerate(symbols + symbols[:order - 1]):
        word = ((word << 1) | (c == "1")) & mask
        wildcard = ((wildcard << 1) | (c == "*")) & mask
        if i < order - 1:
            continue
        if wildcard.bit_count() != 1:
            raise ValueError(f"{path}: wrong wildcard count at start {i + 1 - order}")
        for concrete in (word, word | wildcard):
            if counts[concrete]:
                raise ValueError(f"{path}: repeated concrete word {concrete}")
            counts[concrete] = 1
    if sum(counts) != bound:
        raise ValueError(f"{path}: missing concrete words")
    print(f"{path}: {size} windows, {bound} distinct words, multiplicity one")


if __name__ == "__main__":
    check(int(sys.argv[1]), Path(sys.argv[2]))
