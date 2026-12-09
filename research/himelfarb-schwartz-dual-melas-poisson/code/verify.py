"""Independent trace replay and all-c BCH second moments via Walsh transform."""
import argparse
from collections import Counter
import csv
from pathlib import Path
import time

ROOT = Path(__file__).resolve().parents[1]
FIELDS = ("family k modulus part parts checked sum2 sum3 min2 min2_c max2 max2_c "
          "min3 min3_c max3 max3_c best best_c best_word best_lc "
          "high high_c high_word high_lc seconds").split()
BENCHMARK = [(3, 63, 48, 6), (6, 127, 164, 252), (5, 255, 292, 408)]


def product(a, b, polynomial):
    raw = 0
    for bit in range(b.bit_length()):
        if b >> bit & 1:
            raw ^= a << bit
    while raw.bit_length() >= polynomial.bit_length():
        raw ^= polynomial << (raw.bit_length() - polynomial.bit_length())
    return raw


def trace_polynomial(x, k, polynomial):
    value = x
    for _ in range(k - 1):
        x = product(x, x, polynomial)
        value ^= x
    assert value in (0, 1)
    return value


def powers(k, polynomial):
    q = 1 << k
    result = [1]
    for _ in range(q - 2):
        result.append(product(result[-1], 2, polynomial))
    assert product(result[-1], 2, polynomial) == 1
    assert len(set(result)) == q - 1 and 0 not in result
    return result


def direct(k, power, c, step, trace):
    n = len(power)
    bits = [
        trace[power[i] ^ power[(c + step * i) % n]]
        for i in range(n)
    ]
    windows = Counter(
        sum(bits[(i+j) % n] << (k-1-j) for j in range(k))
        for i in range(n)
    )
    return windows


def linear_complexity(word, k):
    bits = [(word >> (k-1-j)) & 1 for j in range(k)]
    for degree in range(k + 1):
        pivots = {}
        for j in range(degree, k):
            row = sum(bits[j-i] << (i-1) for i in range(1, degree+1))
            rhs = bits[j]
            while row:
                pivot = row.bit_length() - 1
                if pivot not in pivots:
                    pivots[pivot] = row, rhs
                    break
                prior, prior_rhs = pivots[pivot]
                row ^= prior
                rhs ^= prior_rhs
            if row == 0 and rhs:
                break
        else:
            return degree
    raise AssertionError("unreachable")


def extend_linear(basis):
    values = [0]
    for entry in basis:
        values += [x ^ entry for x in values]
    return values


def walsh(values):
    width = 1
    while width < len(values):
        for start in range(0, len(values), 2 * width):
            for i in range(start, start + width):
                a, b = values[i], values[i + width]
                values[i], values[i + width] = a + b, a - b
        width *= 2


def window_maps(k, power, trace, steps):
    q, n = 1 << k, (1 << k) - 1
    log = [0] * q
    for i, x in enumerate(power):
        log[x] = i
    windows = {}
    for step in steps:
        windows[step] = extend_linear([
            sum(trace[power[(log[1 << i]+step*j) % n]] << j for j in range(k))
            for i in range(k)
        ])
    assert all(len(set(words)) == q for words in windows.values())
    inverse = [0] * q
    for x, word in enumerate(windows[steps[1]]):
        inverse[word] = x
    return log, windows[steps[0]], inverse


def bch_m2(k, polynomial, power, trace):
    q, n = 1 << k, (1 << k) - 1
    log, first, inverse = window_maps(k, power, trace, (1, 3))
    ratio = [0] * q
    for x in range(1, q):
        Lx = inverse[first[x]]
        ratio[power[(log[Lx] - 3*log[x]) % n]] += 1
    assert sum(ratio) == n
    assert max(ratio) * (max(ratio) + 1) <= 2 * n
    spectrum = ratio.copy()
    walsh(spectrum)
    trace_dual = extend_linear([
        sum(trace[product(1 << i, 1 << j, polynomial)] << j for j in range(k))
        for i in range(k)
    ])
    ordered_pairs = [0] * q
    for c in range(1, q):
        ordered_pairs[c] = (
            n + (-1)**k * spectrum[trace_dual[power[(-log[c]) % n]]] - 2*ratio[c]
        )
    return ordered_pairs, ratio, spectrum


def checks(data_path):
    with data_path.open(newline="") as stream:
        raw = list(csv.DictReader(stream))
    groups = {}
    for row in raw:
        assert list(row) == FIELDS
        family = row.pop("family")
        seconds = float(row.pop("seconds"))
        values = {key: int(value) for key, value in row.items()}
        values["seconds"] = seconds
        groups.setdefault((family, values["k"]), []).append(values)

    for (family, k), rows in sorted(groups.items(), key=lambda item: (item[0][1], item[0][0])):
        start = time.monotonic()
        q, n = 1 << k, (1 << k) - 1
        polynomial = rows[0]["modulus"]
        assert {row["parts"] for row in rows} == {len(rows)}
        assert sorted(row["part"] for row in rows) == list(range(len(rows)))
        assert {row["modulus"] for row in rows} == {polynomial}
        power = powers(k, polynomial)
        log = {x: j for j, x in enumerate(power)}
        trace = extend_linear([trace_polynomial(1 << j, k, polynomial) for j in range(k)])
        step = 3 if family == "bch" else -1
        if family == "bch":
            pairs, ratio, spectrum = bch_m2(k, polynomial, power, trace)
            assert sum(pairs) == n * (q - (2 if k % 2 else 4))
        for row in rows:
            exponents = range(row["part"], n, row["parts"])
            assert len(exponents) == row["checked"]
            if family == "bch":
                actual = [pairs[power[e]] for e in exponents]
                assert (sum(actual), min(actual), max(actual)) == (
                    row["sum2"], row["min2"], row["max2"])
                assert pairs[row["min2_c"]] == row["min2"]
                assert pairs[row["max2_c"]] == row["max2"]
            witness_counts = {}
            for kind in ("best", "high"):
                c, word = row[kind + "_c"], row[kind + "_word"]
                if c not in witness_counts:
                    witness_counts[c] = direct(k, power, log[c], step, trace)
                assert witness_counts[c][word] == row[kind]
                assert linear_complexity(word, k) == row[kind + "_lc"]
                if kind == "high":
                    assert row[kind + "_lc"] >= (k + 1)//2
        assert sum(row["checked"] for row in rows) == n
        if family == "melas":
            slope_energy = (3*k - (3 if k % 2 else 4)) * (q//4) + 1
            assert sum(row["sum2"] for row in rows) == n * (q - 2)
            assert sum(row["sum3"] for row in rows) == n*n - slope_energy

        if k <= 8:
            assert trace == [trace_polynomial(x, k, polynomial) for x in range(q)]
            direct_m2, direct_m3 = [], []
            for exponent in range(n):
                counts = direct(k, power, exponent, step, trace)
                m2 = sum(v*(v-1) for v in counts.values())
                m3 = sum(v*(v-1)*(v-2) for v in counts.values())
                direct_m2.append(m2)
                direct_m3.append(m3)
                if family == "bch":
                    assert m2 == pairs[power[exponent]]
                if family == "melas" and exponent == 0:
                    value = max(counts.values()), sum(counts.values()), m2, m3
                    assert value == BENCHMARK[k-6]
                    print(f"benchmark {k} {polynomial:#x} {value}", flush=True)
            assert sum(direct_m2) == sum(row["sum2"] for row in rows)
            assert sum(direct_m3) == sum(row["sum3"] for row in rows)
        elapsed = time.monotonic() - start
        # The determinant of the trace pairing ensures the Walsh indices run over F.
        suffix = (f" max_ratio={max(ratio)} energy={sum(v*v for v in ratio)}"
                  f" max_W={max(map(abs, spectrum[1:]))}") if family == "bch" else ""
        print(f"verified {family} {k} {n} parameters{suffix} wall={elapsed:.4f}s", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=ROOT / "data" / "scan.csv")
    checks(parser.parse_args().data)
