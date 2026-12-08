"""Independent exact hull integration and tensor interpolation for RESULT-1.md."""

from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from math import comb, prod


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1],
            a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0])


def facet_normals(vertices):
    normals = set()
    for a, b, c in combinations(vertices, 3):
        normal = cross(sub(b, a), sub(c, a))
        offset = dot(normal, a)
        if offset:
            unit_plane = tuple(F(x) / offset for x in normal)
            if all(dot(unit_plane, v) <= 1 for v in vertices):
                normals.add(unit_plane)
    return sorted(normals)


def mass_and_integrals(vertices, normals):
    faces = [{v for v in vertices if dot(v, normal) == 1} for normal in normals]
    mass = F(0)
    entries = [[F(0) for _ in range(3)] for _ in range(3)]
    for i, face in enumerate(faces):
        assert len(face) >= 3
        center = tuple(F(sum(v[j] for v in face), len(face)) for j in range(3))
        for k, other in enumerate(faces):
            if k == i:
                continue
            edge = face & other
            if len(edge) != 2:
                continue
            a, b = sorted(edge)
            volume = abs(dot(center, cross(a, b))) / 6
            mass += volume
            # The tetrahedron has columns center, a, b and fourth vertex zero.
            # The integral of each barycentric square is volume/10 and of
            # each distinct-coordinate product is volume/20.
            vectors = (center, a, b)
            sums = tuple(sum(v[j] for v in vectors) for j in range(3))
            for j, k in product(range(3), repeat=2):
                entries[j][k] += volume * (
                    sums[j] * sums[k] + sum(v[j] * v[k] for v in vectors)
                ) / 20
    return mass, entries


def raw_excess(v):
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    pairs = basis + ([v] if sum(v) > 1 else [])
    vertices = pairs + [tuple(-x for x in point) for point in pairs]
    normals = facet_normals(vertices)
    k_mass, k = mass_and_integrals(vertices, normals)
    q_mass, q = mass_and_integrals(normals, vertices)
    mass_product = k_mass * q_mass
    delta = 10 * sum(k[j][i] * q[i][j] for i, j in product(range(3), repeat=2))
    return delta - mass_product, mass_product


def value(chamber, point):
    if chamber == 1:
        x, y, z = point
        determinant_scale = x*y + x*z + y*z - 2*x*y*z
        v = tuple(p / determinant_scale for p in (y*z, x*z, x*y))
        excess, _ = raw_excess(v)
        return 450 * determinant_scale**3 * excess / (x*y*z)
    u, w, t = point
    a = 1-u
    b = 1-a*w
    v = (a, b, (1-u)*(1-w)*t)
    excess, _ = raw_excess(v)
    return 60 * (a*b)**3 * excess


def invert(matrix):
    n = len(matrix)
    rows = [list(row) + [F(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        divisor = rows[j][j]
        rows[j] = [x / divisor for x in rows[j]]
        for i in range(n):
            if i != j:
                scale = rows[i][j]
                rows[i] = [x - scale * y for x, y in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]


def points(degree):
    return [F(i + 1, degree + 2) for i in range(degree + 1)]


def reconstruct(chamber, coarse_degrees, degrees):
    nodes = [points(d) for d in coarse_degrees]
    shape = [range(d + 1) for d in coarse_degrees]
    polynomial = {idx: value(chamber, point)
                  for idx, point in zip(product(*shape), product(*nodes))}
    for axis, (axis_nodes, d) in enumerate(zip(nodes, coarse_degrees)):
        inverse = invert([[x**i for i in range(d + 1)] for x in axis_nodes])
        polynomial = {
            idx: sum(c * polynomial[idx[:axis] + (j,) + idx[axis + 1:]]
                     for j, c in enumerate(inverse[idx[axis]]))
            for idx in product(*shape)
        }
    polynomial = {idx: coef for idx, coef in polynomial.items() if coef}
    assert tuple(max(idx[i] for idx in polynomial) for i in range(3)) == degrees
    # Evaluate the reconstructed power polynomial at a fresh set of points,
    # including a feasible point on the transition or lower boundary.
    spot_points = ((F(1, 3), F(5, 6), F(1)), (F(1),)*3) if chamber == 1 else (
        (F(0), F(1, 7), F(1)), (F(0),)*3)
    for point in spot_points + ((F(71, 73), F(47, 53), F(59, 61)),):
        assert sum(c * prod(x**i for x, i in zip(point, idx))
                   for idx, c in polynomial.items()) == value(chamber, point)
    # Solve again, this time in the Bernstein basis at the smaller tensor grid.
    nodes = [points(d) for d in degrees]
    shape = [range(d + 1) for d in degrees]
    values = {idx: sum(c * prod(x**i for x, i in zip(point, term))
                       for term, c in polynomial.items())
              for idx, point in zip(product(*shape), product(*nodes))}
    for axis, (axis_nodes, d) in enumerate(zip(nodes, degrees)):
        inverse = invert([[comb(d, i)*x**i*(1-x)**(d-i) for i in range(d + 1)]
                          for x in axis_nodes])
        values = {
            idx: sum(c * values[idx[:axis] + (j,) + idx[axis + 1:]]
                     for j, c in enumerate(inverse[idx[axis]]))
            for idx in product(*shape)
        }
    return values


def main():
    for chamber, coarse, degrees, count, expected_digest in (
        (1, (5, 5, 5), (5, 5, 5), 171,
         '2fab8c53af4bf4460aeb01d03aca63d5a4f7bf546637351391502f515e6e6231'),
        (2, (9, 9, 6), (9, 7, 4), 179,
         'c8b335fdc895e2f3773c4bcaffaf58b8e5b9b0639589e79b4f976e398a25a76a'),
    ):
        coefficients = reconstruct(chamber, coarse, degrees)
        assert sum(c > 0 for c in coefficients.values()) == count
        assert min(coefficients.values()) == 0
        if chamber == 1:
            assert coefficients[(5, 5, 5)] == 0
            assert all(coefficients[idx] == 64 for idx in ((4, 5, 5), (5, 4, 5), (5, 5, 4)))
        else:
            assert coefficients[(0, 0, 0)] == 20
        encoded = ''.join(f'{i},{j},{k},{c}\n'
                          for (i, j, k), c in coefficients.items()).encode()
        digest = sha256(encoded).hexdigest()
        assert digest == expected_digest
        print(f'chamber {chamber}: {prod(d+1 for d in coarse)} exact hull pairs, '
              f'degree {degrees}, {count} positive, {len(coefficients)-count} zero, '
              f'sha256 {digest}', flush=True)
    for v, expected in (
        ((1, 1, 1), F(1, 10)),
        ((F(1, 2), F(1, 3), F(1, 6)), F(1, 10)),
        # Planar diagonal/off-diagonal moments are 5/18 and 5/36.
        # The bipyramid scales these moments by 3/5. Its polar is a
        # prism over the reflected hexagon. The vertical term is 1/30.
        ((1, 1, 0), F(3, 5)*2*(F(5, 18)**2 - F(5, 36)**2) + F(1, 30)),
    ):
        excess, mass_product = raw_excess(v)
        actual = (1 + excess/mass_product)/10
        assert actual == expected, (v, actual, expected)
        print(f'boundary v={v}: mu={actual}')


if __name__ == '__main__':
    main()
