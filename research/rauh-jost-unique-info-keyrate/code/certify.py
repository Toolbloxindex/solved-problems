"""Exact rational verification of a ternary-Eve less-noisy certificate."""
import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path

from controls import product


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def determinant2(a, b):
    return a[0]*b[1] - a[1]*b[0]


def hull(points):
    """Convex hull of probability rows, in the first two coordinates."""
    points = sorted(set(points))
    def half(sequence):
        edge = []
        for point in sequence:
            while len(edge) >= 2:
                u = [edge[-1][i]-edge[-2][i] for i in range(2)]
                v = [point[i]-edge[-2][i] for i in range(2)]
                if determinant2(u, v) > 0:
                    break
                edge.pop()
            edge.append(point)
        return edge
    return half(points)[:-1] + half(reversed(points))[:-1]


def linear_product(forms):
    """Homogeneous polynomial in the three barycentric coordinates."""
    out = {(0, 0, 0): F(1)}
    for form in forms:
        nxt = {}
        for exponents, coeff in out.items():
            for i, value in enumerate(form):
                terms = list(exponents)
                terms[i] += 1
                key = tuple(terms)
                nxt[key] = nxt.get(key, 0) + coeff*value
        out = nxt
    return out


def polynomial(triangle, matrix, terms):
    """Multiply a sum of reciprocal forms by all six denominators."""
    means = [list(q) + r for q, r in zip(triangle, product(triangle, matrix))]
    assert min(min(row) for row in means) > 0
    forms = list(zip(*means))
    out = {}
    for omitted, coeff in terms:
        if coeff:
            for monomial, factor in linear_product(
                    form for i, form in enumerate(forms) if i not in omitted).items():
                out[monomial] = out.get(monomial, 0) + coeff*factor
    return out


def certify_hull(j_given_t, matrix, max_depth=7):
    points = hull(j_given_t)
    assert len(points) >= 3
    directions = [(1, 0), (0, 1), (-1, -1)]
    directions += [(matrix[0][i]-matrix[2][i], matrix[1][i]-matrix[2][i])
                   for i in range(3)]
    weights = (-1, -1, -1, 1, 1, 1)
    first = [((i,), weights[i]*direction[0]**2)
             for i, direction in enumerate(directions)]
    second = [((i,), weights[i]*direction[1]**2)
              for i, direction in enumerate(directions)]
    determinant = [((i,j), weights[i]*weights[j]*determinant2(directions[i],directions[j])**2)
                   for i,j in combinations(range(6),2)]
    stack = [((points[0], points[i], points[i+1]), 0) for i in range(1,len(points)-1)]
    leaves = reached = 0
    while stack:
        triangle, depth = stack.pop()
        reached = max(reached, depth)
        polynomials = [polynomial(triangle, matrix, terms) for terms in (first, second, determinant)]
        if all(all(c >= 0 for c in poly.values()) for poly in polynomials):
            leaves += 1
            continue
        if depth == max_depth:
            raise ValueError(f"Unable to certify triangle at depth {depth}")
        a,b,c = triangle
        def mid(x,y):
            return tuple((u+v)/2 for u,v in zip(x,y))
        ab,bc,ca = mid(a,b),mid(b,c),mid(c,a)
        stack.extend((child,depth+1) for child in ((a,ab,ca),(ab,b,bc),(ca,bc,c),(ab,bc,ca)))
    return {"hull_vertices": len(points), "triangles_verified": leaves, "maximum_depth": reached}


def signed_rows(matrix, rhs):
    """Exact solution of a full-rank square matrix equation by elimination."""
    n = len(matrix)
    aug = [list(row)+list(b) for row,b in zip(matrix,rhs)]
    for i in range(n):
        j = next(j for j in range(i,n) if aug[j][i])
        aug[i],aug[j] = aug[j],aug[i]
        aug[i] = [x/aug[i][i] for x in aug[i]]
        for j in range(n):
            if j != i:
                aug[j] = [x-aug[j][i]*y for x,y in zip(aug[j],aug[i])]
    return [row[n:] for row in aug]


def verify(data):
    prior = list(map(F,data["prior"]))
    s,y,matrix = [[[F(x) for x in row] for row in data[key]] for key in ("s_given_j","y_given_j","matrix")]
    assert len(prior) == 3 and sum(prior) == 1 and min(prior) > 0
    for m in (s,y,matrix):
        assert len(m) == 3 and all(len(row) == 3 and sum(row) == 1 for row in m)
    assert all(min(row) > 0 for m in (s,y) for row in m)
    joint = [[[prior[j]*s[j][i]*y[j][k] for j in range(3)] for k in range(3)] for i in range(3)]
    j_given_t = [tuple(x/sum(row) for x in row) for slab in joint for row in slab]
    z_given_t = product(j_given_t,matrix)
    assert all(min(row) > 0 and sum(row) == 1 for row in z_given_t)
    j_given_s = [list(row) for row in zip(*[[prior[j]*x for x in row] for j,row in enumerate(s)])]
    j_given_s = [[x/sum(row) for x in row] for row in j_given_s]
    y_given_s,z_given_s = product(j_given_s,y),product(j_given_s,matrix)
    sim = signed_rows(z_given_s,y_given_s)
    assert product(z_given_s,sim) == y_given_s
    negative = min((value,i,j) for i,row in enumerate(sim) for j,value in enumerate(row))
    value,i,j = negative
    assert value < 0
    certificate = certify_hull(j_given_t,matrix)
    result = {"negative_entry": str(value), "negative_entry_row": i,
              "negative_entry_column": j, **certificate}
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("input",type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(json.loads(args.input.read_text())), indent=2))


if __name__ == "__main__":
    main()
