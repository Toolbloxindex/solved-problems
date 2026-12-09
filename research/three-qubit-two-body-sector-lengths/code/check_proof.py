"""Dense Pauli replay for the proof, independent of the search's Pauli implementation."""

import json
from itertools import product

import numpy as np

I, X, Y, Z = map(np.array, ([[1, 0], [0, 1]], [[0, 1], [1, 0]],
                           [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]))


def kron3(a, b, c):
    return np.kron(np.kron(a, b), c)


PAULIS = (X, Y, Z)
OPS = np.array([[kron3(a, b, I) for a, b in product(PAULIS, repeat=2)],
                [kron3(I, a, b) for a, b in product(PAULIS, repeat=2)],
                [kron3(a, I, b) for a, b in product(PAULIS, repeat=2)]])
J_MATRIX = kron3(1j*Y, 1j*Y, 1j*Y)
ROOT3 = np.sqrt(3.0)


def outer(v):
    return np.outer(v, v.conj())


def tensor(rho):
    return np.trace(OPS @ rho, axis1=-2, axis2=-1).real


def maxerr(left, right):
    return float(np.max(np.abs(left-right)))


def paired_basis(density):
    values, vectors = np.linalg.eigh(density)
    used = []
    weights = []
    for value, vector in zip(values[::-1], vectors.T[::-1]):
        u = vector.copy()
        for v in used:
            u -= np.vdot(v, u)*v
        size = np.linalg.norm(u)
        if size < 1.e-6:
            continue
        u /= size
        used.extend((u, J_MATRIX @ u.conj()))
        weights.append(2*value)
    assert len(used) == 8
    return np.array(weights), np.array(used)


def spectral_check(rho, errors):
    tau = (rho + J_MATRIX @ rho.conj() @ J_MATRIX.conj().T) / 2
    t = tensor(rho)
    weights, basis = paired_basis(tau)
    assert np.min(weights) > -2.e-14
    assert np.max(np.diff(weights)) < 2.e-14
    paired = [sum(outer(v) for v in basis[k:k+2])/2 for k in range(0, 8, 2)]
    vectors = np.array([tensor(q) for q in paired])
    pure = np.array([tensor(outer(u)) for u in basis[::2]])
    means = np.cumsum(vectors, axis=0)/np.arange(1, 5)[:, None, None]
    coeff = np.arange(1, 5)*(weights-np.r_[weights[1:], 0.])
    checks = {
        "paired_orthogonality": maxerr(basis @ basis.conj().T, np.eye(8)),
        "spectral_reconstruction": maxerr(sum(w*q for w, q in zip(weights, paired)), tau),
        "spin_flip_sector_invariance": maxerr(t, tensor(tau)),
        "pure_vs_paired_tensor": maxerr(vectors, pure),
        "gram_identity": maxerr(vectors.reshape(4, 27) @ vectors.reshape(4, 27).T, 4*np.eye(4)-1),
        "mean_norm_squared": maxerr(np.sum(means*means, axis=(1, 2)), [3., 1., 1/3, 0.]),
        "convex_coeff_mass": abs(float(coeff.sum())-1.),
        "convex_reconstruction": maxerr(sum(a*m for a, m in zip(coeff, means)), t),
    }
    for key, value in checks.items():
        errors[key] = max(errors.get(key, 0.), value)
        assert value < 2.e-11, (key, value)

    def unit(v):
        length = np.linalg.norm(v)
        return v/length if length else np.eye(9)[0]

    for minus in range(3):
        directions = np.array([unit(t[j]) if j != minus else -unit(pure[0, j])
                               for j in range(3)])
        bound = np.sum(directions*t)
        pure_bound = np.sum(directions*pure[0])
        terms = np.sum(directions*means, axis=(1, 2))
        lengths = np.linalg.norm(t, axis=1)
        assert lengths.sum()-2*lengths[minus] <= bound+2.e-11
        assert np.all(terms <= ROOT3+2.e-11)
        assert pure_bound <= ROOT3+2.e-11
        assert bound <= ROOT3+2.e-11


def facet_check():
    errors = []
    for z, weight in product(np.linspace(0.0, 1/ROOT3, 65), (0., .17, .45, .8, 1.)):
        center = (ROOT3+z)/2
        half_width = np.sqrt(max(0., (3-z*z)/2-center*center))
        x, y = center+half_width, center-half_width
        v, w = np.zeros(8), np.zeros(8)
        v[[4, 2, 1]], w[[4, 2, 1]] = (x, x+y, y), (y, x+y, x)
        rho = weight * outer(v/np.linalg.norm(v)) + (1-weight)*outer(w/np.linalg.norm(w))
        expected = np.array([weight*x+(1-weight)*y, weight*y+(1-weight)*x, z])
        errors.append(maxerr(np.linalg.norm(tensor(rho), axis=1), expected))
        scale = .731
        scaled = scale*rho + (1-scale)*np.eye(8)/8
        errors.append(maxerr(np.linalg.norm(tensor(scaled), axis=1), scale*expected))
    assert max(errors) < 2.e-14
    return len(errors), max(errors)


def sphere_check(rng):
    errors = []
    while len(errors) < 256:
        r = np.abs(rng.normal(size=3))
        r /= np.linalg.norm(r)
        if r.sum()-2*r.min() > 1.:
            continue
        a, b, c = (1-r)/2
        v = np.zeros(8)
        v[[0, 6, 5, 3]] = np.sqrt([1-(a+b+c)/2, (a+b-c)/2, (a+c-b)/2, (b+c-a)/2])
        errors.append(maxerr(np.linalg.norm(tensor(outer(v)), axis=1), ROOT3*r[[2, 0, 1]]))
    assert max(errors) < 2.e-14
    return len(errors), max(errors)


def main():
    rng = np.random.default_rng(625514)
    cases = [np.eye(8)/8, outer(np.eye(8)[0]), np.diag([.25]*4+[0]*4)]
    for rank in range(1, 9):
        for _ in range(64):
            factor = rng.normal(size=(8, rank)) + 1j*rng.normal(size=(8, rank))
            density = factor @ factor.conj().T
            cases.append(density/np.trace(density).real)
    errors = {}
    for density in cases:
        spectral_check(density, errors)
    facet_count, facet_error = facet_check()
    sphere_count, sphere_error = sphere_check(rng)
    print(json.dumps({"dense_states": len(cases), "signed_bounds_per_state": 3,
                      "max_residuals": errors, "facet_and_radial_cases": facet_count,
                      "max_facet_and_radial_error": facet_error, "sphere_cases": sphere_count,
                      "max_sphere_error": sphere_error}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
