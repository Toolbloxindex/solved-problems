"""Independently replay the witness using integer polynomial arithmetic."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import lcm
import json
from pathlib import Path


DENOMINATOR = 100
HULL = (7, 1, 8, 6, 2, 0, 3)
PAYOFF = (3865711, -14005564, 12460661)


def int100(value):
    numerator = DENOMINATOR * Fraction(value)
    assert numerator.denominator == 1
    return numerator.numerator


def lin(values):
    return dict(zip(((1, 0, 0), (0, 1, 0), (0, 0, 1)), values))


def multiply(a, b):
    result = defaultdict(int)
    for (i, j, k), x in a.items():
        for (u, v, w), y in b.items():
            result[i+u, j+v, k+w] += x*y
    return result


def scaled_add(a, b, scale):
    for powers, value in b.items():
        a[powers] += scale*value


def certify(c, m, scale, vertices=HULL):
    rows = [tuple(sum(row[j]*m[j][k] for j in range(3)) for k in range(3))
            for row in c]
    assert all(min(row) > 0 for row in rows)
    g = [(1, 0), (0, 1), (-1, -1)]
    g += [(m[0][i]-m[2][i], m[1][i]-m[2][i]) for i in range(3)]
    weights = (-1,-1,-1,1,1,1)
    coefficient_counts = []
    for i in range(1,len(vertices)-1):
        ids = (vertices[0],vertices[i],vertices[i+1])
        forms = [lin(values) for values in zip(*(c[k]+tuple(scale*v for v in rows[k]) for k in ids))]
        h00,h01,h11 = [defaultdict(int) for _ in range(3)]
        for idx,(u,v) in enumerate(g):
            rest = {(0,0,0): 1}
            for k, form in enumerate(forms):
                if k != idx:
                    rest = multiply(rest, form)
            scaled_add(h00,rest,weights[idx]*u*u)
            scaled_add(h01,rest,weights[idx]*u*v)
            scaled_add(h11,rest,weights[idx]*v*v)
        determinant = multiply(h00,h11)
        scaled_add(determinant,multiply(h01,h01),-1)
        assert all(min(poly.values()) > 0 for poly in (h00,h11,determinant))
        coefficient_counts.append([len(poly) for poly in (h00,h11,determinant)])

    return coefficient_counts


def log_lower_near_one(value):
    """Directed rational lower bound on log(1+x), for |x| < 1."""
    x = value - 1
    assert abs(x) < 1
    partial = sum((-1)**(n+1)*x**n/n for n in range(1,7))
    return partial - abs(x)**7/(7*(1-abs(x)))


def log_two_upper():
    # log 2 = 2 atanh(1/3), with a positive geometric tail.
    a = Fraction(1,3)
    partial = 2*sum(a**(2*k+1)/(2*k+1) for k in range(10))
    return partial + 2*a**21/(21*(1-a*a))


def verify(inputs):
    prior = list(map(int100, inputs["prior"]))
    s, y, m = [[[int100(value) for value in row] for row in inputs[key]]
               for key in ("s_given_j", "y_given_j", "matrix")]
    assert len(prior) == 3 and sum(prior) == 100 and min(prior) > 0
    assert all(len(table) == 3 for table in (s, y, m))
    assert all(len(row) == 3 and sum(row) == 100 for table in (s, y, m) for row in table)
    assert all(min(row) > 0 for table in (s, y) for row in table)

    c = [tuple(prior[j]*s[j][a]*y[j][b] for j in range(3))
         for a, b in product(range(3), repeat=2)]
    r = [tuple(sum(row[j]*m[j][k] for j in range(3)) for k in range(3))
         for row in c]
    assert all(min(row) > 0 for row in r)
    assert sum(map(sum, r)) == 100**4

    def turn(a, b, d):
        return ((b[0]-a[0])*(d[1]-a[1]) - (b[1]-a[1])*(d[0]-a[0]))
    normalized = [tuple(Fraction(v, sum(row)) for v in row[:2]) for row in c]
    for i, index in enumerate(HULL):
        a,b,d = [normalized[HULL[(i+k) % len(HULL)]] for k in range(3)]
        assert turn(a,b,d) > 0
        assert all(turn(a,b,p) >= 0 for p in normalized)
        assert normalized[index] == a

    coefficient_counts = certify(c, m, 100)
    endpoint = [[2997*v+100 for v in row] for row in m]
    assert all(sum(row) == 300000 for row in endpoint)
    endpoint_counts = certify(c, endpoint, 300000)

    w_z = [Fraction(sum(PAYOFF[i//3]*row[k] for i,row in enumerate(r)),100**4) for k in range(3)]
    w_y1 = Fraction(sum(PAYOFF[i//3]*sum(c[i]) for i in (1,4,7)),100**3)
    assert w_z == [0,0,35028]
    assert w_y1 == -Fraction(6597675,1250)
    separation = -w_y1/max(map(abs,PAYOFF))
    bound = 2*separation**2
    assert bound > Fraction(28,10**8)
    ratio_y1 = [1-Fraction(w, 300*max(map(abs,PAYOFF))) for w in PAYOFF]
    assert all(sum((ratio_y1[i//3]-1)*row[k] for i,row in enumerate(r)) <= 0
               for k in range(3))
    dual_ln = sum(Fraction(sum(c[3*i+1]),100**3)*log_lower_near_one(ratio_y1[i])
                  for i in range(3))
    assert dual_ln > 0 and dual_ln/log_two_upper() > Fraction(80,10**8)

    return {"triangles": [[HULL[0],HULL[i],HULL[i+1]] for i in range(1,len(HULL)-1)],
            "positive_coefficient_counts": coefficient_counts,
            "uniform_garbling_end": "1/1000",
            "garbling_end_positive_coefficient_counts": endpoint_counts,
            "payoff_times_p_sz": list(map(str,w_z)),
            "payoff_times_p_sy_column_1": str(w_y1),
            "marginal_l1_half_lower_bound": str(separation),
            "pinsker_ui_strictly_greater_than_bits": "28/100000000",
            "entropy_dual_ui_strictly_greater_than_bits": "80/100000000",
            "source_counts_denominator": 100**4,
            "source_counts_by_sy": r}


def determinant(a):
    x,y,z = a
    return (x[0]*(y[1]*z[2]-y[2]*z[1])
            - x[1]*(y[0]*z[2]-y[2]*z[0])
            + x[2]*(y[0]*z[1]-y[1]*z[0]))


def cramer_row(matrix, target):
    scale = determinant(matrix)
    assert scale != 0
    return [determinant(matrix[:i] + [target] + matrix[i+1:])/scale for i in range(3)]


def verify_latent(inputs):
    prior = list(map(Fraction,inputs["prior"]))
    s,y,m,d = [[[Fraction(v) for v in row] for row in inputs[k]]
               for k in ("s_given_j","y_given_j","matrix","latent_to_eve")]
    assert min(prior) > 0 and sum(prior) == 1
    assert all(min(row) > 0 for mat in (s,y,d) for row in mat)
    assert all(sum(row) == 1 for mat in (s,y,m,d) for row in mat)
    j_given_t = [cramer_row(m,row) for row in d]
    assert all(min(row) > 0 and sum(row) == 1 for row in j_given_t)
    minimum = Fraction(1)
    for a,b in product(range(3),repeat=2):
        unnormalized = [prior[j]*s[j][a]*y[j][b] for j in range(3)]
        conditional = [v/sum(unnormalized) for v in unnormalized]
        latent_weights = cramer_row(j_given_t,conditional)
        assert sum(latent_weights) == 1
        minimum = min(minimum,*latent_weights)
    assert minimum == Fraction(359547715,15557163573)
    endpoint_scale = 3000000
    endpoint_integer = [[(2997000*v+1000) for v in row] for row in m]
    assert all(v.denominator == 1 for row in endpoint_integer for v in row)
    endpoint_integer = [[v.numerator for v in row] for row in endpoint_integer]
    rays = [tuple(int(v*lcm(*(x.denominator for x in row))) for v in row) for row in j_given_t]
    counts = certify(rays,endpoint_integer,endpoint_scale,(0,1,2))
    p_sj = [[prior[j]*s[j][a] for j in range(3)] for a in range(3)]
    p_sz = [[sum(p_sj[a][j]*m[j][k] for j in range(3)) for k in range(3)] for a in range(3)]
    p_sy = [[sum(p_sj[a][j]*y[j][k] for j in range(3)) for k in range(3)] for a in range(3)]
    assert determinant(p_sz) != 0
    # The right equation is P_SZ K=P_SY, so solve its columns by Cramer.
    coefficients = cramer_row(list(zip(*p_sz)),list(zip(*p_sy))[1])
    assert coefficients[2] == -Fraction(58991749,891039000)
    return {"minimum_latent_probability": str(minimum),
            "positive_coefficient_counts": counts,
            "negative_entry": str(coefficients[2])}

if __name__ == "__main__":
    data = Path(__file__).resolve().parents[1] / "data"
    certificate = verify(json.loads((data / "candidate-100.json").read_text()))
    certificate["second_witness"] = verify_latent(json.loads((data / "latent-candidate.json").read_text()))
    print(json.dumps(certificate, indent=2))
