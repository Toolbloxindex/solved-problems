"""Exact finite controls: quota assignment counts and tile connectivity."""

from collections import deque
from functools import lru_cache

from cube import signatures, top_counts, top_options, water_fill
from puzzle import neighbors


def count_assignments(allowed, counts):
    """Count assignments by a quota-vector recurrence independent of traversal."""
    colors = tuple(counts)
    encoded = tuple(tuple(colors.index(c) for c in opt) for opt in allowed)

    @lru_cache(maxsize=None)
    def count(i, remaining):
        if i == len(encoded):
            return 1
        total = 0
        for color in encoded[i]:
            if remaining[color]:
                adjusted = list(remaining)
                adjusted[color] -= 1
                total += count(i + 1, tuple(adjusted))
        return total

    return count(0, tuple(counts.values()))


def first_assignment(allowed, counts):
    from cube import assignments
    return next(assignments(allowed, counts))


def top_control(n):
    instances = {}
    allowed = top_options(n)
    for a in signatures(n):
        _, r, h = water_fill(a)
        key = tuple(sorted(r)), h
        instances.setdefault(key, []).append(a)
    results = []
    for (r, h), inputs in sorted(instances.items()):
        counts = top_counts(r, h)
        total = count_assignments(allowed, counts)
        first = first_assignment(allowed, counts)
        seen = {first}
        queue = deque([first])
        while queue:
            state = queue.popleft()
            for successor, _ in neighbors(state):
                if successor not in seen:
                    seen.add(successor)
                    queue.append(successor)
        assert len(seen) == total
        results.append({
            "tiles": r,
            "vacancies": h,
            "ordered_signatures": inputs,
            "states": len(seen),
        })
    return results


if __name__ == "__main__":
    import json
    from time import process_time
    start = process_time()
    results = top_control(5)
    print(json.dumps(results, indent=2))
    print("seconds", process_time() - start, "instances", len(results),
          "states", sum(r["states"] for r in results))
