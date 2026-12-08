"""Tangle port order NW, NE, SE, SW. Gluings are crossing-free."""
from collections import defaultdict

from kh import Diagram, Partition


class Drawing:
    def __init__(self):
        self.arcs = []
        self.crossings = []
        self.count = 0
        self.basepoint = None

    def ports(self):
        start = self.count
        self.count += 4
        return tuple(range(start, start + 4))

    def join(self, a, b):
        self.arcs.append((a, b))

    def horizontal(self, twists):
        if twists == 0:
            a, b, c, d = self.ports()
            self.join(a, b)
            self.join(c, d)
            return a, b, c, d
        cells = [self.ports() for _ in range(abs(twists))]
        for a, b, c, d in cells:
            # Counterclockwise, with underpass first.
            self.crossings.append((a, d, c, b) if twists > 0 else (b, a, d, c))
        for left, right in zip(cells, cells[1:]):
            self.join(left[1], right[0])
            self.join(left[2], right[3])
        return cells[0][0], cells[-1][1], cells[-1][2], cells[0][3]

    @staticmethod
    def rotate(tangle):
        a, b, c, d = tangle
        return d, a, b, c

    def sum(self, left, right):
        self.join(left[1], right[0])
        self.join(left[2], right[3])
        return left[0], right[1], right[2], left[3]

    def box(self, coefficients):
        """Vertical embedding of Conway fraction [a] or [a,b]."""
        a = coefficients[0]
        if len(coefficients) == 1:
            tangle = self.horizontal(a)
        else:
            b = coefficients[1]
            tangle = self.sum(self.rotate(self.horizontal(-b)), self.horizontal(a))
        return self.rotate(tangle)

    def partition(self):
        parts = Partition(self.count)
        for a, b in self.arcs:
            parts.join(a, b)
        return parts

    def finish(self, smoothing=None):
        crossings = list(self.crossings)
        parts = self.partition()
        if smoothing is not None:
            index, resolution = smoothing
            a, b, c, d = crossings.pop(index)
            pairs = ((a, d), (b, c)) if resolution else ((a, b), (c, d))
            for u, v in pairs:
                parts.join(u, v)
        assert self.basepoint is not None
        edge_ids = {parts.root(self.basepoint): 0}
        pd = tuple(tuple(edge_ids.setdefault(parts.root(x), len(edge_ids)) for x in crossing)
                   for crossing in crossings)
        assert len({edge for crossing in pd for edge in crossing}) == 2 * len(pd)
        circles = len({parts.root(x) for x in range(self.count)}) - 2 * len(pd)
        ends = defaultdict(list)
        for k, crossing in enumerate(pd):
            for slot, edge in enumerate(crossing):
                ends[edge].append((k, slot))
        assert all(len(ports) == 2 for ports in ends.values())
        unseen = {(k, slot) for k in range(len(pd)) for slot in range(4)}
        incoming = set()
        components = circles
        alternating = True
        while unseen:
            first = min(unseen)
            current = first
            visits = []
            while current in unseen:
                k, slot = current
                out = (k, (slot + 2) % 4)
                incoming.add(current)
                visits.append(slot % 2)
                unseen.remove(current)
                unseen.remove(out)
                left, right = ends[pd[k][out[1]]]
                current = right if left == out else left
            assert current == first
            components += 1
            alternating &= all(a != b for a, b in zip(visits, visits[1:] + visits[:1]))
        signs = tuple(1 if ((k, 0) in incoming) == ((k, 3) in incoming) else -1
                      for k in range(len(pd)))
        return Diagram(pd, signs, circles), components, alternating


def closure(width, bands):
    """Each band is (left strand index, fraction coefficients)."""
    drawing = Drawing()
    top = list(range(width))
    drawing.count = width
    drawing.basepoint = top[0]
    tips = top.copy()
    starts = []
    for left, coefficients in bands:
        starts.append(len(drawing.crossings))
        a, b, c, d = drawing.box(coefficients)
        drawing.join(tips[left], a)
        drawing.join(tips[left + 1], b)
        tips[left:left + 2] = [d, c]
    for a, b in zip(top, tips):
        drawing.join(a, b)
    return drawing, starts


def pairing(coefficients):
    drawing = Drawing()
    ports = drawing.box(coefficients)
    parts = drawing.partition()
    for a, b, c, d in drawing.crossings:
        parts.join(a, c)
        parts.join(b, d)
    return tuple(tuple(i for i, p in enumerate(ports) if parts.root(p) == parts.root(q))
                 for q in ports)


def pretzel(fractions):
    drawing = Drawing()
    boxes = [drawing.box(cf) for cf in fractions]
    starts = [sum(sum(map(abs, cf)) for cf in fractions[:k]) for k in range(len(fractions))]
    tangle = boxes[0]
    for next_box in boxes[1:]:
        tangle = drawing.sum(tangle, next_box)
    a, b, c, d = tangle
    drawing.basepoint = a
    drawing.join(a, b)
    drawing.join(c, d)
    return drawing, starts
