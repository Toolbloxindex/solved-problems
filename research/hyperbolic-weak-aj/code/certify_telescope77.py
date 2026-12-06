#!/usr/bin/env python3
"""Check the four-state 7_7 telescope and its endpoint in Laurent polynomials."""

import ctypes
import json
from pathlib import Path


class GMPInteger(ctypes.Structure):
    _fields_ = [("allocated", ctypes.c_int), ("size", ctypes.c_int),
                ("limbs", ctypes.c_void_p)]


def load_gmp():
    try:
        lib = ctypes.CDLL("libgmp.so.10")
    except OSError:
        return None
    ptr = ctypes.POINTER(GMPInteger)
    lib.__gmpz_init.argtypes = lib.__gmpz_clear.argtypes = [ptr]
    lib.__gmpz_init.restype = lib.__gmpz_clear.restype = None
    lib.__gmpz_mul.argtypes = [ptr, ptr, ptr]
    lib.__gmpz_mul.restype = None
    lib.__gmpz_import.argtypes = [ptr, ctypes.c_size_t, ctypes.c_int, ctypes.c_size_t,
                                 ctypes.c_int, ctypes.c_size_t, ctypes.c_void_p]
    lib.__gmpz_import.restype = None
    lib.__gmpz_export.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_size_t), ctypes.c_int,
                                 ctypes.c_size_t, ctypes.c_int, ctypes.c_size_t, ptr]
    lib.__gmpz_export.restype = ctypes.c_void_p
    return lib


GMP = load_gmp()


def multiply_integers(a, b):
    if GMP is None or min(a.bit_length(), b.bit_length()) < 40000:
        return a*b
    left, right, product = (GMPInteger() for _ in range(3))
    for value in (left, right, product):
        GMP.__gmpz_init(value)
    try:
        for number, slot in ((a, left), (b, right)):
            data = abs(number).to_bytes((number.bit_length()+7)//8, "little")
            GMP.__gmpz_import(slot, len(data), -1, 1, 0, 0, data)
        GMP.__gmpz_mul(product, left, right)
        data = ctypes.create_string_buffer((a.bit_length()+b.bit_length()+7)//8)
        count = ctypes.c_size_t()
        GMP.__gmpz_export(data, ctypes.byref(count), -1, 1, 0, 0, product)
        result = int.from_bytes(data.raw[:count.value], "little")
        return -result if (a < 0) != (b < 0) else result
    finally:
        for value in (left, right, product):
            GMP.__gmpz_clear(value)


def packed_product(left, right):
    min_left = [min(e[k] for e in left) for k in range(3)]
    min_right = [min(e[k] for e in right) for k in range(3)]
    width_left = [max(e[k] for e in left)-min_left[k] for k in range(3)]
    width_right = [max(e[k] for e in right)-min_right[k] for k in range(3)]
    dimensions = [a+b+1 for a, b in zip(width_left, width_right)]
    du, dv, dx = dimensions
    size = du*dv*dx
    if size > 2000000 or size > len(left)*len(right)//12:
        return None
    norm = min(len(left), len(right))*max(map(abs, left.values()))*max(map(abs, right.values()))
    digit_bytes = (norm.bit_length()+8)//8
    radix = 1 << (8*digit_bytes)

    def encode(terms, lower, width):
        stop = width[0]+du*(width[1]+dv*width[2])+1
        positive = bytearray(stop*digit_bytes)
        negative = bytearray(stop*digit_bytes)
        for (u, v, x), coeff in terms.items():
            slot = u-lower[0]+du*(v-lower[1]+dv*(x-lower[2]))
            target = positive if coeff > 0 else negative
            start = slot*digit_bytes
            target[start:start+digit_bytes] = abs(coeff).to_bytes(digit_bytes, "little")
        return int.from_bytes(positive, "little")-int.from_bytes(negative, "little")

    encoded = multiply_integers(encode(left, min_left, width_left),
                                encode(right, min_right, width_right))
    data = encoded.to_bytes(size*digit_bytes, "little", signed=True)
    lower = [a+b for a, b in zip(min_left, min_right)]
    carry = 0
    terms = {}
    for slot in range(size):
        start = slot*digit_bytes
        value = int.from_bytes(data[start:start+digit_bytes], "little")+carry
        carry = value >= radix//2
        if carry:
            value -= radix
        if value:
            ux, local_u = divmod(slot, du)
            local_x, local_v = divmod(ux, dv)
            terms[lower[0]+local_u, lower[1]+local_v, lower[2]+local_x] = value
    assert carry == (encoded < 0)
    return terms


class Laurent:
    """Sparse integer Laurent polynomial in (u,V,X)."""

    def __init__(self, value=0):
        self.terms = value if isinstance(value, dict) else ({(0, 0, 0): value} if value else {})

    def __bool__(self):
        return bool(self.terms)

    def __add__(self, other):
        if not isinstance(other, Laurent):
            other = Laurent(other)
        terms = self.terms.copy()
        for exp, coeff in other.terms.items():
            terms[exp] = terms.get(exp, 0) + coeff
        return Laurent(self.clean(terms))

    __radd__ = __add__

    def __neg__(self):
        return Laurent({exp: -coeff for exp, coeff in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if not isinstance(other, Laurent):
            other = Laurent(other)
        left, right = self.terms, other.terms
        if len(left) > len(right):
            left, right = right, left
        if len(left)*len(right) >= 30000:
            packed = packed_product(left, right)
            if packed is not None:
                return Laurent(self.clean(packed))
        terms = {}
        for (u, v, x), coeff in left.items():
            for (i, j, k), value in right.items():
                exp = u+i, v+j, x+k
                terms[exp] = terms.get(exp, 0) + coeff*value
        return Laurent(self.clean(terms))

    __rmul__ = __mul__

    def __pow__(self, exponent):
        if len(self.terms) == 1:
            (u, v, x), value = next(iter(self.terms.items()))
            assert exponent >= 0 or value in (-1, 1)
            value = value**exponent if exponent >= 0 else (-1 if value == -1 and exponent%2 else 1)
            return Laurent({(u*exponent, v*exponent, x*exponent): value})
        assert exponent >= 0
        result = Laurent(1)
        for _ in range(exponent):
            result *= self
        return result

    @staticmethod
    def clean(terms):
        return {k: v for k, v in terms.items() if v}

    def substitute_x(self, shift, remove=False):
        terms = {}
        for (u, v, x), coeff in self.terms.items():
            exp = u+shift*x, v, 0 if remove else x
            terms[exp] = terms.get(exp, 0)+coeff
        return Laurent(self.clean(terms))

    def coeff(self, degree):
        return Laurent({(u, v, 0): coeff for (u, v, x), coeff in self.terms.items() if x == degree})

    def size(self):
        return len(self.terms)


def row_product(row, matrix):
    return [sum(row[i]*matrix[i][j] for i in range(len(row))) for j in range(len(matrix[0]))]


def matrix_product(a, b):
    return [row_product(row, b) for row in a]


def row_add(a, b):
    return [x+y for x, y in zip(a, b)]


def shift(matrix, exponent):
    return [[entry.substitute_x(exponent) for entry in row] for row in matrix]


u = Laurent({(1, 0, 0): 1})
v = Laurent({(0, 1, 0): 1})
x = Laurent({(0, 0, 1): 1})
zero = Laurent()


def input_data():
    terms = json.loads(Path('data/stage3-habiro77.json').read_text())['coefficients_by_shift']
    h = [Laurent({(5*e-d, -e, 0): c for d, e, c in row}) for row in terms]
    target = [h[0], zero, zero, zero]
    d = Laurent(1)
    for i, coefficient in zip(range(-5, 1), h[1:]):
        w = v*u**i
        pole = 1-w*x
        e = [[pole, -u*w*(1-x)**2*pole], [-x**-1, u*w*(x-2)]]
        g = [[zero, pole], [w*x**-1-1, 2-2*w]]
        matrix = [[x*e[a//2][b//2]*g[a%2][b%2] for b in range(4)] for a in range(4)]
        target = row_product(target, matrix)
        d *= pole**2
        target[0] += coefficient*d
    q = (1-u*v*x)**2*(1-u*x)**3
    z = [[2*u*(v-x), (1+u*x)*(1-u*v*x)],
         [(1+u*x)*(v*x**-1-1), 2*(1-u*v*x)]]
    z = [[entry*(u*v)**-1*(1-u**-5*v*x)**2 for entry in row] for row in z]
    s = x*(-u-2*u**2*v+u**2*v*(u+1)*x)
    t = u**2*v*x*(1-x)**2*(1-u*v*x)
    q2 = q.substitute_x(1)
    common = q*q2
    a = [[entry*s*q2 for entry in row] for row in z]
    b = [[entry*t.substitute_x(1) for entry in row] for row in matrix_product(shift(z, 1), z)]
    right = row_add([entry*common for entry in target[:2]],
                    row_product([entry.substitute_x(1) for entry in target[2:]],
                                [[entry*q2 for entry in row] for row in z]))
    return h, target, d, q, z, t, common, a, b, right


def solve_coefficients(common, a, b, right, degree):
    assert all(k >= 0 for row in a+b for item in row for _, _, k in item.terms)
    assert all(k >= 0 for item in right for _, _, k in item.terms)
    assert not right[1].coeff(0)
    ca = [[[e.coeff(k) for e in row] for row in a] for k in range(degree+1)]
    cb = [[[e.coeff(k) for e in row] for row in b] for k in range(degree+1)]
    cc = [common.coeff(k) for k in range(degree+1)]
    assert not ca[0][0][1] and not ca[0][0][0] and not ca[0][1][1]
    assert not cb[0][0][1] and not (cb[0][0][0]-u) and not (cb[0][1][1]-1)
    first = u-1
    denominator = [first]
    multipliers = [first]
    particular = [[right[0].coeff(0), zero]]
    homogeneous = [[-ca[0][1][0]-cb[0][1][0], first]]
    for k in range(1, degree+1):
        value = [item.coeff(k)*denominator[-1] for item in right]
        hom_value = [zero, zero]
        scale = Laurent(1)
        for j in range(k-1, -1, -1):
            step = k-j
            matrix = [[scale*(u**j*ca[step][r][c] + u**(2*j)*cb[step][r][c]
                              - (cc[step] if r == c else 0))
                       for c in range(2)] for r in range(2)]
            value = row_add(value, [-z for z in row_product(particular[j], matrix)])
            hom_value = row_add(hom_value, [-z for z in row_product(homogeneous[j], matrix)])
            scale *= multipliers[j]
        d0 = u**(2*k+1)-1
        d1 = u**(2*k)-1
        off = u**k*ca[0][1][0]+u**(2*k)*cb[0][1][0]
        particular.append([d1*value[0]-off*value[1], d0*value[1]])
        homogeneous.append([d1*hom_value[0]-off*hom_value[1], d0*hom_value[1]])
        multipliers.append(d0*d1)
        denominator.append(denominator[-1]*multipliers[-1])
    return particular, homogeneous, multipliers, denominator


def certify_specialization(poly):
    """Prove its V=u^h substitution is nonzero for every integer h at least 6."""
    assert all(x == 0 for _, _, x in poly.terms)
    lead_u, lead_v, _ = max(poly.terms, key=lambda exp: (exp[1],exp[0]))
    cutoff = max([(u_exp-lead_u)//(lead_v-v_exp)+1
                  for u_exp, v_exp, _ in poly.terms if v_exp < lead_v]+[6])
    for h in range(6, cutoff):
        terms = {}
        for (u_exp, v_exp, _), coefficient in poly.terms.items():
            degree = u_exp+h*v_exp
            terms[degree] = terms.get(degree,0)+coefficient
        assert any(terms.values()), ('identically singular color',h)
    print('Scalar denominator is nonzero for all h >= 6, unique leading term from', cutoff, flush=True)


def main():
    h, target, d, q, z, t, common, a, b, right = input_data()
    print('Cleared target sizes:', [item.size() for item in target], flush=True)
    part, hom, multipliers, den = solve_coefficients(common, a, b, right, 13)
    column = 1 if hom[13][1] else 0
    free_den = hom[13][column]
    free_num = -part[13][column]
    assert free_den
    print('Free-parameter sizes:', free_num.size(), free_den.size(), flush=True)
    certify_specialization(free_den)
    n = [zero, zero]
    scale = Laurent(1)
    for k in range(12, -1, -1):
        n = row_add(n, [scale*x**k*(free_den*p+free_num*f) for p, f in zip(part[k], hom[k])])
        scale *= multipliers[k]
    den = den[12]*free_den
    print('Numerator sizes:', [item.size() for item in n], flush=True)
    left = row_add(row_product([item.substitute_x(1) for item in n], a),
                   row_product([item.substitute_x(2) for item in n], b))
    left = row_add(left, [-common*item for item in n])
    assert all(not (lhs-den*rhs) for lhs, rhs in zip(left, right)), 'telescope'
    print('The cleared two-component telescope is a polynomial identity.', flush=True)
    n1 = row_add(row_product([item.substitute_x(1)*t for item in n], z),
                 [-den*q*item for item in target[2:]])
    numerator = [q*item for item in n]+n1
    endpoint = [item.substitute_x(1, remove=True) for item in numerator]
    endpoint_den = den*(d*q).substitute_x(1, remove=True)*(u*v)*(1-u)**3
    e = [-u+u**2*v*(u-1), Laurent(1)]
    # W_{h-1,1} and W_{h-2,1}, multiplied by (1-u)^3, split by degree in h.
    constant = [-2*u+2*u*v, -(1-u)-2*u+v*(1+u)]
    linear = [(1-u)*(1+u*v), (1-u)*(1+v)]
    for w, expected in ((constant, sum((j-5)*item for j, item in enumerate(h))), (linear, sum(h))):
        lhs = sum(value*e[i//2]*w[i%2] for i, value in enumerate(endpoint))
        assert not (lhs-endpoint_den*expected), 'endpoint'
    print('Both coefficients of the affine endpoint identity vanish.', flush=True)


if __name__ == '__main__':
    main()
