"""Exact finite-star shuffle tests and cost measurements for the Stage 1 reduction."""
from functools import cache
from fractions import Fraction
from itertools import combinations, product
from hashlib import sha256
import json
import math
import resource
import sys
import time


def in_star(word, generators):
    """Direct segmentation DP, independent of the shuffle automaton."""
    good = {0}
    for start in range(len(word)):
        if start in good:
            for generator in generators:
                if generator and word.startswith(generator, start):
                    good.add(start + len(generator))
    return len(word) in good


def exactly_shuffle(words, generators, state_limit=None):
    """Reachability through the product of path positions and a subset automaton."""
    generators = frozenset(generators) - {""}
    proper = {u[:i] for u in generators for i in range(1, len(u))}

    @cache
    def transition(states, letter):
        result = set()
        for state in states:
            suffix = state + letter
            if suffix in proper:
                result.add(suffix)
            if suffix in generators:
                result.add("")
        return frozenset(result)

    # A group's positions are sorted because its source words are identical.
    distinct = sorted(set(words))
    initial = tuple((0,) * words.count(word) for word in distinct)
    frontier = {(initial, frozenset({""}))}
    total = sum(map(len, words))
    counts = [1]
    nodes = 1
    digest = sha256()
    start = time.process_time()
    for layer in range(total + 1):
        for state in sorted((positions, sorted(prefixes)) for positions, prefixes in frontier):
            digest.update(json.dumps(state, separators=(",", ":"), ensure_ascii=True).encode())
            digest.update(b"\n")
        digest.update(b"|\n")
        if not frontier or layer == total:
            return dict(
                yes=any("" in prefixes for _, prefixes in frontier),
                letters=total, depth=layer, states=nodes, width=max(counts),
                frontier_sha256=digest.hexdigest(),
                cpu_seconds=round(time.process_time() - start, 6),
                peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
            )
        next_frontier = set()
        for positions, prefixes in frontier:
            for group, (word, group_positions) in enumerate(zip(distinct, positions)):
                for index, position in enumerate(group_positions):
                    if position == len(word) or (index and position == group_positions[index - 1]):
                        continue
                    following = transition(prefixes, word[position])
                    if not following:
                        continue
                    updated = list(group_positions)
                    updated[index] += 1
                    updated.sort()
                    new_positions = positions[:group] + (tuple(updated),) + positions[group + 1:]
                    next_frontier.add((new_positions, following))
                    if state_limit is not None and nodes + len(next_frontier) > state_limit:
                        raise RuntimeError(f"state limit {state_limit} reached at layer {layer + 1}")
        frontier = next_frontier
        nodes += len(frontier)
        counts.append(len(frontier))
    raise AssertionError("unreachable")


def witness(words, generators):
    """Search at complete generator boundaries and return an indexed trace."""
    finish = tuple(map(len, words))

    def consume(generator, positions):
        if not generator:
            yield positions, ()
            return
        for index, (word, position) in enumerate(zip(words, positions)):
            if position < len(word) and word[position] == generator[0]:
                updated = positions[:index] + (position + 1,) + positions[index + 1:]
                for end, rest in consume(generator[1:], updated):
                    yield end, (index, *rest)

    @cache
    def search(positions):
        if positions == finish:
            return ()
        for generator in sorted(set(generators) - {""}):
            for end, path in consume(generator, positions):
                rest = search(end)
                if rest is not None:
                    return path + rest
        return None

    trace = search((0,) * len(words))
    if trace is None:
        return None
    positions = [0] * len(words)
    letters = []
    for index in trace:
        letters.append(words[index][positions[index]])
        positions[index] += 1
    output = "".join(letters)
    assert tuple(positions) == finish and in_star(output, generators)
    return dict(words=words, trace=trace, output=output)


def reduction(generators, letter, values, bins, target, scale=None):
    assert all(value > 0 for value in values) and sum(values) == bins * target
    assert target >= 0 and bins >= 0
    nonempty = sorted(set(generators) - {""})
    assert all(set(word) != {letter} for word in nonempty)
    u = max(nonempty, key=lambda word: Fraction(word.count(letter), len(word) - word.count(letter)))
    v = u.replace(letter, "")
    P, Q = u.count(letter), len(v)
    ratio = Fraction(P, Q)
    assert ratio > 0
    p, q = ratio.numerator, ratio.denominator

    def balance(word):
        return q * word.count(letter) - p * (len(word) - word.count(letter))

    balanced = {word for word in generators if balance(word) == 0}
    bound = max(abs(balance(word[:i])) for word in balanced for i in range(len(word) + 1))
    d = p * Q
    if scale is None:
        scale = math.ceil(Fraction((len(values) + 2) * bound, d)) + 1
    filler = (v * (scale * target) + letter * (P * scale * target)) * bins
    jobs = tuple(letter * (P * scale * x) + v * (scale * x) for x in values)
    return (filler, *jobs), dict(
        u=u, v=v, P=P, Q=Q, p=p, q=q, M=bound, S=scale, C=d * scale,
        proof_scale=d * scale > (len(values) + 1) * bound,
    )


def packed(values, bins, target):
    """Independent source oracle, treating equal items as separate indices."""
    return any(
        all(sum(x for x, b in zip(values, labels) if b == k) == target for k in range(bins))
        for labels in product(range(bins), repeat=len(values))
    )


def known_reproductions():
    # Test every 4-letter binary input and independently extract all complements.
    filler, output = "bbaaab", "ab" * 5
    dp_results = [
        word for letters in product("ab", repeat=4)
        if exactly_shuffle((filler, word := "".join(letters)), {"ab"})["yes"]
    ]
    complements = set()
    for positions in combinations(range(len(output)), len(filler)):
        if "".join(output[i] for i in positions) == filler:
            complements.add("".join(c for i, c in enumerate(output) if i not in positions))
    assert dp_results == sorted(complements) == ["aabb"]
    balanced = ["".join(w) for w in product("ab", repeat=6) if w.count("a") == 3]
    accepted = [w for w in balanced if in_star(w, {"ab", "b"})]
    assert accepted == [w for w in balanced if in_star(w, {"ab"})] == ["ababab"]
    return dict(filter={"filler": filler, "output": output, "complements": dp_results,
                        "candidates": 16},
                balanced={"candidates": len(balanced), "accepted": accepted})


def differential_check():
    """Compare the subset automaton to generator-boundary search on tiny inputs."""
    words = ("", "a", "b", "ab", "ba")
    generators = ("", "a", "b", "ab", "ba", "aa")
    cases = 0
    for lhs, rhs in product(words, repeat=2):
        for flags in product((False, True), repeat=len(generators)):
            target = {word for word, include in zip(generators, flags) if include}
            direct = witness((lhs, rhs), target) is not None
            assert exactly_shuffle((lhs, rhs), target)["yes"] == direct
            cases += 1
    return cases


LANGUAGES = {
    "F1": ("b", "ab", "ba"),
    "F3": ("c", "bc", "abc", "cab"),
    "F4": ("b", "ab", "aab", "baa"),
    "epsilon-F3": ("", "c", "bc", "abc", "cab"),
}


def trial(name, values, bins, target, scale=None, state_limit=1_000_000, verify=True):
    generators = LANGUAGES[name]
    words, params = reduction(generators, "a", values, bins, target, scale)
    # Every full shuffle has zero balance, so only zero-balance factors can be used.
    a_weight, other_weight = params["q"], params["p"]
    balanced = {word for word in generators
                if a_weight * word.count("a") == other_weight * (len(word) - word.count("a"))}
    result = exactly_shuffle(words, balanced, state_limit=state_limit)
    expected = packed(values, bins, target)
    if verify:
        assert result["yes"] == expected, (name, values, bins, target, scale, result)
    return dict(language=name, generators=generators, values=values, bins=bins, target=target,
                oracle=expected, parameters=params, **result)


def main():
    if len(sys.argv) > 1 and sys.argv[1] == "growth":
        results = []
        for m in range(1, 8):
            values = (4,) * (3 * m - m) + (5,) * m
            start = time.process_time()
            try:
                results.append(trial("F1", values, m, 13))
            except RuntimeError as err:
                words, params = reduction(LANGUAGES["F1"], "a", values, m, 13)
                results.append(dict(bins=m, values=values, target=13, parameters=params,
                                    letters=sum(map(len, words)), stopped=str(err),
                                    cpu_seconds=round(time.process_time() - start, 6),
                                    peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
                break
        print(json.dumps(results, indent=2))
        return
    requested = [
        trial(name, values, 2, 3, scale)
        for name, scales in (("F1", (3, 4, 5)), ("F3", (2,)), ("F4", (3, 4)))
        for scale in scales for values in ((2, 1, 3), (2, 2, 2))
    ]
    strict = [trial("F1", (4, 4, 5), 1, 13)]
    for values in ((4, 4, 4, 4, 5, 5), (4, 4, 4, 4, 4, 6)):
        try:
            strict.append(trial("F1", values, 2, 13, 1, verify=False))
        except RuntimeError as err:
            strict.append(dict(values=values, bins=2, target=13, scale=1, stopped=str(err)))
    requested.extend(trial("epsilon-F3", values, 2, 3, 2)
                     for values in ((2, 1, 3), (2, 2, 2)))
    below = trial("F4", (2, 2, 2), 2, 3, 2, verify=False)
    under_scale = strict[-1]
    assert under_scale["yes"] and not under_scale["oracle"]
    words, _ = reduction(LANGUAGES["F1"], "a", tuple(under_scale["values"]), 2, 13, 1)
    certificate = witness(words, LANGUAGES["F1"])
    assert certificate is not None
    words_f4, _ = reduction(LANGUAGES["F4"], "a", (2, 2, 2), 2, 3, 2)
    certificate_f4 = witness(words_f4, LANGUAGES["F4"])
    assert below["yes"] == (certificate_f4 is not None)
    print(json.dumps(dict(known=known_reproductions(), requested=requested,
                          differential_cases=differential_check(), strict=strict,
                          f4_scale_two=below, f4_scale_two_witness=certificate_f4,
                          underscaling_certificate=certificate), indent=2))


if __name__ == "__main__":
    main()
