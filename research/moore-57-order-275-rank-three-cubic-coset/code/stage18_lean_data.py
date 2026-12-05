#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Print the pinned F5 columns and Gram coordinates for the Lean checks."""
from redteam17_check import matrices, principal


def main():
    groups = {1: [], 2: []}
    for matching, line, b, v in matrices():
        if not matching or any(max(row) > 2 for row in v[:2*matching]):
            continue
        pivots = principal(b)
        if len(pivots) > 4:
            continue
        columns = [[row[i] for row in b] for i in pivots]
        groups[matching].append(f'    ({line}, {pivots}, {columns})')
    assert tuple(map(len, groups.values())) == (10, 9)
    for matching, entries in groups.items():
        print(f'def matching{matching} : List Certificate := [')
        print(',\n'.join(entries))
        print(']')
        print()


if __name__ == '__main__':
    main()
