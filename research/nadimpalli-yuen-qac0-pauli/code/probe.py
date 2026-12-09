#!/usr/bin/env python3
"""Replay exact Choi spectra of a finite H/S/X/controlled-phase circuit sample."""

import argparse
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import random
import resource
import sys
import time

import numpy as np


def evolve(n, a, gates, advice):
    """Rows are input strings. Entries are Gaussian integers over sqrt(2)^h."""
    indices = np.arange(1 << (n + a))
    states = np.zeros((1 << n, len(indices)), dtype=np.complex128)
    rows = np.arange(1 << n)
    if advice == "zero":
        states[rows, rows] = 1
        h = 0
    elif advice == "ghz" and a >= 2:
        states[rows, rows] = 1
        states[rows, rows | (((1 << a) - 1) << n)] = 1
        h = 1
    else:
        raise ValueError(f"unsupported advice: {advice}")
    for gate, *wires in gates:
        bit = 1 << wires[0]
        if gate == "CZ":
            mask = sum(1 << wire for wire in wires)
            states[:, (indices & mask) == mask] *= -1
        elif gate == "X":
            states = states[:, indices ^ bit]
        elif gate == "S":
            states[:, (indices & bit) != 0] *= 1j
        elif gate == "H":
            first = indices[(indices & bit) == 0]
            second = first | bit
            lo, hi = states[:, first], states[:, second]
            states[:, first], states[:, second] = lo + hi, lo - hi
            h += 1
        else:
            raise ValueError(f"unknown gate: {gate}")
    if h + n + 2 > 52:
        raise ValueError("precision guarantee for Gaussian-integer arithmetic exceeded")
    assert np.all(np.sum(states.real**2 + states.imag**2, axis=1) == 2**h)
    return states, h


def walsh_rows(values):
    width = 1
    while width < values.shape[1]:
        blocks = values.reshape((len(values), -1, 2 * width))
        left = blocks[..., :width].copy()
        right = blocks[..., width:].copy()
        blocks[..., :width] = left + right
        blocks[..., width:] = left - right
        width *= 2
    return values


def spectrum(n, a, gates, advice="zero"):
    """Return one exact degree histogram per output Pauli I/X/Y/Z."""
    states, h = evolve(n, a, gates, advice)
    # The output wire is the highest bit. Matrix multiplication over binary64
    # is exact here: each real or imaginary dot product is a sum of integers,
    # and Cauchy-Schwarz bounds the sum of absolute contributions by 2**h.
    lo, hi = (np.ascontiguousarray(part) for part in np.split(states, 2, axis=1))
    ll = lo @ lo.conj().T
    hh = hi @ hi.conj().T
    lh = lo @ hi.conj().T
    basis = np.arange(1 << n)
    flips = basis[:, None] ^ basis
    weights = [(p | q).bit_count() for p in range(1 << n) for q in range(1 << n)]
    denominator = 1 << (2 * (h + n + 1))
    histograms = {}
    for symbol, mat in (
        ("I", ll + hh), ("X", lh + lh.conj().T),
        ("Y", 1j * (lh - lh.conj().T)), ("Z", ll - hh)
    ):
        vals = walsh_rows(mat[basis, flips].copy()).ravel()
        totals = [0] * (n + 2)
        shift = int(symbol != "I")
        for weight, val in zip(weights, vals, strict=True):
            totals[weight + shift] += int(val.real)**2 + int(val.imag)**2
        histograms[symbol] = tuple(Fraction(value, denominator) for value in totals)
    assert histograms["I"] == (Fraction(1, 4),) + (0,) * (n + 1)
    assert sum(map(sum, histograms.values())) <= 1
    return histograms


def sparse_choi_spectrum(n, a, gates, advice):
    """Independent small check using sparse ket paths and literal Pauli traces."""
    output = 1 << (n + a - 1)
    columns = []
    for x in range(1 << n):
        h = int(advice == "ghz")
        state = {x: 1}
        if advice == "ghz":
            state[x | (((1 << a) - 1) << n)] = 1
        for gate, *wires in gates:
            bit = 1 << wires[0]
            if gate == "H":
                h += 1
                mixed = {}
                for y, amp in state.items():
                    lo, hi = y & ~bit, y | bit
                    mixed[lo] = mixed.get(lo, 0) + amp
                    mixed[hi] = mixed.get(hi, 0) + amp * (-1 if y & bit else 1)
                state = {y: amp for y, amp in mixed.items() if amp}
            elif gate == "X":
                state = {y ^ bit: amp for y, amp in state.items()}
            elif gate == "S":
                state = {y: amp * (1j if y & bit else 1) for y, amp in state.items()}
            else:
                mask = sum(1 << wire for wire in wires)
                state = {y: amp * (-1 if y & mask == mask else 1) for y, amp in state.items()}
        columns.append(state)
    grouped = {}
    for x, state in enumerate(columns):
        for y, amp in state.items():
            entries = grouped.setdefault(y & ~output, {})
            entries[x | ((1 << n) if y & output else 0)] = amp
    choi = {}
    for entries in grouped.values():
        for i, left in entries.items():
            for j, right in entries.items():
                choi[i, j] = choi.get((i, j), 0) + left * complex(right).conjugate()
    result = {sym: [0] * (n + 2) for sym in "IXYZ"}
    for pauli in product("IXYZ", repeat=n + 1):
        coeff = 0
        for index in range(1 << (n + 1)):
            phase = 1
            other = index
            for qubit, symbol in enumerate(pauli):
                bit = 1 << qubit
                if symbol in "XY":
                    other ^= bit
                sign = -1 if index & bit else 1
                if symbol == "Y":
                    phase *= 1j * sign
                elif symbol == "Z":
                    phase *= sign
            coeff += phase * choi.get((index, other), 0)
        assert coeff.imag == 0
        result[pauli[-1]][sum(symbol != "I" for symbol in pauli)] += int(coeff.real)**2
    denominator = 1 << (2 * (h + n + 1))
    return {sym: tuple(Fraction(x, denominator) for x in values) for sym, values in result.items()}


def truth_table(n, label):
    hist = [0] * (n + 1)
    for mask in range(1 << n):
        coeff = 0
        for x in range(1 << n):
            value = x.bit_count() % 2 if label == "parity" else int(x == (1 << n) - 1)
            coeff += (-1)**(value + (x & mask).bit_count())
        hist[mask.bit_count()] += Fraction(coeff**2, 1 << (2 * n))
    return hist


def sample_circuit(n, a, depth, pattern, seed):
    rng = random.Random(seed)
    t = n + a - 1
    gates = []
    layers = []
    for q in range(t + 1):
        if rng.randrange(4) == 0:
            gates.append(("H", q))
    for layer in range(depth):
        selectable_aux = list(range(n, t))
        if layer == depth - 1:
            selected = rng.sample(range(t), rng.randrange(1, t + 1))
            blocks = [tuple(selected + [t])]
        elif pattern == "gadget":
            inputs = list(range(n))
            rng.shuffle(inputs)
            rng.shuffle(selectable_aux)
            count = min(n, len(selectable_aux))
            blocks = [tuple(inputs[j::count] + [wire])
                      for j, wire in enumerate(selectable_aux[:count])]
        else:
            order = list(range(t + 1))
            rng.shuffle(order)
            blocks = []
            while len(order) >= 2:
                width = rng.randrange(2, min(len(order), 6) + 1)
                blocks.append(tuple(order[:width]))
                order = order[width:]
        seen = set()
        for block in blocks:
            assert len(block) >= 2 and seen.isdisjoint(block)
            seen.update(block)
            if pattern == "gadget" or rng.randrange(2) == 0:
                gates.extend((("H", block[-1]), ("CZ", *block), ("H", block[-1])))
            else:
                gates.append(("CZ", *block))
        layers.append(blocks)
        for q in range(t + 1):
            if rng.randrange(5) == 0:
                gates.append((rng.choice(("X", "H", "S")), q))
    return gates, layers


def verify():
    cases = []
    for label, n in (("parity", 4), ("and", 4), ("and", 5)):
        if label == "parity":
            gates = [(gate, *wires) for q in range(n)
                     for gate, wires in (("H", (n,)), ("CZ", (q, n)), ("H", (n,)))]
        else:
            gates = [("H", n), ("CZ", *range(n + 1)), ("H", n)]
        exact = spectrum(n, 1, gates)
        assert exact == sparse_choi_spectrum(n, 1, gates, "zero")
        walsh = truth_table(n, label)
        assert tuple([0] + [v / 4 for v in walsh]) == exact["Z"]
        assert sum(exact["X"]) == sum(exact["Y"]) == 0
        cases.append({
            "label": f"{label}_{n}", "walsh": [str(v) for v in walsh],
            "choi": [str(v) for v in map(sum, zip(*exact.values()))],
        })
    assert cases[0]["walsh"][4] == "1"
    assert sum(map(Fraction, cases[1]["walsh"][3:])) == Fraction(5, 64)
    assert sum(map(Fraction, cases[2]["walsh"][3:])) == Fraction(1, 16)
    # Identity checks the output shift and the genuinely off-diagonal X/Y sector.
    identity = spectrum(1, 0, [])
    assert [identity[p][2] for p in "XYZ"] == [Fraction(1, 4)] * 3
    assert identity == sparse_choi_spectrum(1, 0, [], "zero")

    gadget_checks = {}
    for label, n, a, layers, mask in (
        ("depth3_parity7", 7, 2, (((0, 1), (2, 3), (4, 5), (6, 8)),
                                  ((1, 3), (5, 8)), ((3, 8),)), (1 << 7) - 1),
        ("depth3_two_copies", 4, 3, (((0, 4),), ((0, 5),), ((4, 5, 6),)), 1),
    ):
        output = 1 << (n + a - 1)
        gates = []
        classical = []
        for layer in layers:
            assert len({q for gate in layer for q in gate}) == sum(map(len, layer))
            for *controls, target in layer:
                gates.extend((("H", target), ("CZ", *controls, target), ("H", target)))
                classical.append((sum(1 << q for q in controls), 1 << target))
        for x in range(1 << n):
            bits = x
            for controls, target in classical:
                if bits & controls == controls:
                    bits ^= target
            assert bool(bits & output) == bool((x & mask).bit_count() % 2)
        hist = spectrum(n, a, gates)
        expected = [0] * (n + 2)
        expected[1 + mask.bit_count()] = Fraction(1, 4)
        assert hist["Z"] == tuple(expected) and sum(hist["X"]) + sum(hist["Y"]) == 0
        gadget_checks[label] = {"cz_layers": layers, "Z": list(map(str, hist["Z"]))}

    for seed, (depth, pattern, advice) in enumerate(
        product((2, 3), ("gadget", "random"), ("zero", "ghz")), start=9100
    ):
        gates, layers = sample_circuit(4, 3, depth, pattern, seed)
        assert spectrum(4, 3, gates, advice) == sparse_choi_spectrum(4, 3, gates, advice)
        if depth == 2:
            for width, z in ((1, Fraction(2)), (2, Fraction(7, 5))):
                deleted = {block for block in layers[0] if sum(q < 4 for q in block) > width}
                pruned = []
                first_layer_gates = iter(layers[0])
                for gate in gates:
                    if gate[0] == "CZ" and (block := next(first_layer_gates, None)) in deleted:
                        assert gate[1:] == block
                        continue
                    pruned.append(gate)
                for sym, weights in spectrum(4, 3, pruned, advice).items():
                    if sym != "I":
                        assert 4 * sum(z**i * w for i, w in enumerate(weights[1:])) <= 18
    return {"calibrations": cases, "independent_exact_checks": 12,
            "pruned_weighted_moment_checks": 24, "depth3_gadget_checks": gadget_checks}


def sweep(out, trials):
    with out.open("w", encoding="utf-8") as file:
        for n, a, depth, trial in product(range(4, 9), range(2, 9), (2, 3), range(trials)):
            seed = ((n * 100 + a) * 10 + depth) * 100 + trial
            pattern = ("gadget", "random")[trial % 2]
            advice = "ghz" if trial % 4 >= 2 else "zero"
            gates, layers = sample_circuit(n, a, depth, pattern, seed)
            tick = time.process_time()
            hist = spectrum(n, a, gates, advice)
            elapsed = time.process_time() - tick
            row = {
                "n": n, "a": a, "depth": depth, "seed": seed,
                "pattern": pattern, "advice": advice, "cz_layers": layers,
                "gates": gates, "choi_by_output": {
                    p: list(map(str, values)) for p, values in hist.items()
                }, "cpu_seconds": round(elapsed, 6)
            }
            print(json.dumps(row, separators=(",", ":"), sort_keys=True), file=file, flush=True)
    print(json.dumps({"peak_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                      "python": sys.version.split()[0], "numpy": np.__version__}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--trials", type=int, default=8)
    args = parser.parse_args()
    print(json.dumps(verify(), indent=2))
    if args.out:
        sweep(args.out, args.trials)
