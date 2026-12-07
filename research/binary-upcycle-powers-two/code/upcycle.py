#!/usr/bin/env python3
"""Binary one-wildcard windows: exact coverage, overlap balance and Euler replay."""
from collections import Counter, defaultdict
from pathlib import Path


DATA = Path(__file__).resolve().parents[1] / "data"


def windows(cycle, n):
    extended = cycle + cycle[:n - 1]
    return [extended[start:start + n] for start in range(len(cycle))]


def verify(cycle, n):
    """Direct cyclic expansion, independent of the graph and cube code."""
    assert len(cycle) == 1 << (n - 1)
    assert set(cycle) <= {"0", "1", "*"}
    counts = Counter()
    for window in windows(cycle, n):
        assert window.count("*") == 1
        counts.update(window.replace("*", bit) for bit in "01")
    assert len(counts) == 1 << n and set(counts.values()) == {1}
    return len(counts)


def cube_edge(pattern):
    return int(pattern.replace("*", "0"), 2), 1 << (len(pattern) - 1 - pattern.index("*"))


def pattern(edge, n):
    low, bit = edge
    split = n - bit.bit_length()
    word = format(low, f"0{n}b")
    return word[:split] + "*" + word[split + 1:]


def cube_matching(edges, n):
    assert len(edges) == 1 << (n - 1)
    partners = {}
    for low, bit in edges:
        assert bit and bit & (bit - 1) == 0 and low & bit == 0
        high = low | bit
        assert 0 <= low < high < 1 << n and low not in partners and high not in partners
        partners[low] = partners[high] = bit
    return partners


def balance(edges, n):
    net = Counter()
    for edge in edges:
        word = pattern(edge, n)
        net[word[:-1]] += 1
        net[word[1:]] -= 1
    return +net, -net


def euler_components(edges, n):
    outgoing = defaultdict(list)
    for edge in sorted(edges, reverse=True):
        word = pattern(edge, n)
        outgoing[word[:-1]].append(word)
    cycles = []
    for start in sorted(outgoing):
        if not outgoing[start]:
            continue
        trail = []
        stack = [(start, "")]
        while stack:
            vertex, label = stack[-1]
            if outgoing[vertex]:
                word = outgoing[vertex].pop()
                stack.append((word[1:], word[0]))
            else:
                trail.append(stack.pop()[1])
        cycles.append("".join(reversed(trail)))
    assert sum(map(len, cycles)) == len(edges)
    return cycles


def load(name, n):
    cycle = (DATA / f"{name}.txt").read_text().strip()
    print(f"{name}: direct coverage {verify(cycle, n)}", flush=True)
    edges = {cube_edge(word) for word in windows(cycle, n)}
    cube_matching(edges, n)
    assert balance(edges, n) == (Counter(), Counter())
    cycles = euler_components(edges, n)
    assert len(cycles) == 1
    verify(cycles[0], n)
    return edges
