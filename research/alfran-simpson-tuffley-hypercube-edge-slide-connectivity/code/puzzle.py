"""Constructive reconfiguration of supported tiles on nonempty cube vertices."""

from cube import bits


class Puzzle:
    def __init__(self, labels):
        self.labels = [None, *labels]
        self.slides = []

    def step(self, u, v):
        """One legal elementary tile-vacancy slide (or passage through a vacancy)."""
        assert (u ^ v).bit_count() == 1
        a, b = self.labels[u], self.labels[v]
        assert a == 0 or b == 0
        if a == b:
            return
        assert (a | b) & (u & v)
        self.labels[u], self.labels[v] = b, a
        self.slides.append((u, v))

    def clear(self, target, avoid_coordinate, fixed, fixed_blank=None):
        """Place a vacancy at target while leaving the fixed three cells alone."""
        path = [target]
        while self.labels[path[-1]] and path[-1].bit_count() > 1:
            v = path[-1]
            path.append(v ^ next(bits(v ^ self.labels[v])))
        if self.labels[path[-1]]:
            color = path[-1]
            blanks = [
                v for v, label in enumerate(self.labels)
                if label == 0 and v != fixed_blank
            ]
            blank = next((v for v in blanks if v & color), None)
            if blank is None:
                for v in blanks:
                    w = v | color
                    if w not in fixed and w != fixed_blank and self.labels[w] != color:
                        self.step(v, w)
                        blank = w
                        break
            if blank is None:
                raise ValueError("the available vacancies do not suffice")
            if blank not in path and blank & avoid_coordinate:
                self.step(blank, blank ^ avoid_coordinate)
                blank ^= avoid_coordinate
            while blank not in path:
                choices = blank ^ color
                if fixed_blank is not None and blank & fixed_blank == fixed_blank:
                    choices = fixed_blank ^ color
                drop = next(bits(choices))
                self.step(blank, blank ^ drop)
                blank ^= drop
            path = path[:path.index(blank) + 1]
        for upper, lower in zip(reversed(path[:-1]), reversed(path[1:])):
            self.step(upper, lower)

    def adjacent(self, u, v):
        """Swap labels at adjacent cells that accept both labels."""
        if u > v:
            u, v = v, u
        i, k = self.labels[u], self.labels[v]
        assert (u ^ v).bit_count() == 1 and (i | k) & u == (i | k)
        if i == k:
            return
        if not i or not k:
            self.step(u, v)
            return
        low, high = u ^ k, v ^ k
        start = len(self.slides)
        self.clear(high, k, (u, v))
        self.clear(low, k, (u, v), high)
        preparation = self.slides[start:]
        self.step(u, low)
        self.step(v, u)
        self.step(low, high)
        self.step(high, v)
        for a, b in reversed(preparation):
            self.step(a, b)

    def comparable(self, u, v):
        """Swap endpoint labels along a chain and restore its internal labels."""
        lower, upper = sorted((u, v))
        chain = [lower]
        for bit in bits(lower ^ upper):
            chain.append(chain[-1] | bit)
        for i in range(len(chain) - 1, 0, -1):
            self.adjacent(chain[i - 1], chain[i])
        for i in range(1, len(chain) - 1):
            self.adjacent(chain[i], chain[i + 1])

    def jump(self, u, v):
        """Swap two endpoint labels accepted at both endpoints."""
        if u == v or self.labels[u] == self.labels[v]:
            return
        meet = u & v
        assert meet and (self.labels[u] | self.labels[v]) & meet == (
            self.labels[u] | self.labels[v]
        )
        if meet in (u, v):
            self.comparable(u, v)
            return
        self.comparable(meet, u)
        self.comparable(meet, v)
        self.comparable(meet, u)

    def canonicalize(self, target):
        """Rotate balanced discrepancy cycles. Uses no configuration search."""
        target = [None, *target]
        todo = {
            v for v, (a, b) in enumerate(zip(self.labels, target)) if a != b
        }
        while todo:
            # Follow label edges until a cycle closes. Its labels are distinct.
            current = self.labels[min(todo)]
            vertices, seen = [], {}
            while current not in seen:
                seen[current] = len(vertices)
                v = min(v for v in todo if self.labels[v] == current)
                vertices.append(v)
                current = target[v]
            cycle = vertices[seen[current]:]
            colors = [self.labels[v] for v in cycle]
            restore = None
            if 0 in colors:
                j = colors.index(0)
                vacancy = cycle[j]
                reserve = None
            else:
                union = 0
                for c in colors:
                    union |= c
                blanks = [v for v, label in enumerate(self.labels) if label == 0]
                reserve = next((v for v in blanks if v & union), None)
                if reserve is None:
                    c = colors[0]
                    source = next(v for v in blanks if self.labels[v | c] != c)
                    reserve = source | c
                    assert reserve not in cycle
                    self.step(source, reserve)
                    restore = (source, reserve)
                j = next(j for j, c in enumerate(colors) if c & reserve)
                vacancy = cycle[j]
                self.jump(reserve, vacancy)
            cycle = cycle[j:] + cycle[:j]
            for v in cycle[1:]:
                self.jump(vacancy, v)
                vacancy = v
            if reserve is not None:
                self.jump(vacancy, reserve)
            if restore is not None:
                self.step(*restore)
            todo.difference_update(cycle)
        assert self.labels == target
        return self.slides


def neighbors(labels):
    """Enumerate exactly the elementary legal tile-vacancy swaps."""
    for u, left in enumerate(labels, 1):
        for bit in bits(len(labels) ^ u):
            v = u | bit
            right = labels[v - 1]
            if ((left == 0) != (right == 0)) and (left | right) & u:
                state = list(labels)
                state[u - 1], state[v - 1] = right, left
                yield tuple(state), (u, v)
