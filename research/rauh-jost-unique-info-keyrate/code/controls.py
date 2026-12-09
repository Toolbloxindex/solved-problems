"""Exact controls and a posterior-resampling certificate in rational arithmetic."""
from fractions import Fraction as F
import json


def marginal(p, axes):
    out = {}
    for key, weight in p.items():
        ind = tuple(key[axis] for axis in axes)
        out[ind] = out.get(ind, F(0)) + weight
    return out


def product(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def certify_zero(p, simulation):
    """Match both marginals with Q(s,y,z)=P(s,z) simulation[z][y]."""
    assert all(min(row) >= 0 and sum(row) == 1 for row in simulation)
    q = {(s, y, z): weight * prob
         for (s, z), weight in marginal(p, (0, 2)).items()
         for y, prob in enumerate(simulation[z]) if weight and prob}
    assert marginal(q, (0, 1)) == marginal(p, (0, 1))
    assert marginal(q, (0, 2)) == marginal(p, (0, 2))
    return q


def posterior(channel, prior):
    output = [sum(x*p for x, p in zip(col, prior)) for col in zip(*channel)]
    return [[a*p/mass for a, p in zip(col, prior)] for col, mass in
            zip(zip(*channel), output)]


def resampling(eve, auxiliary, prior):
    """Construct Eve-to-latent simulator for the auxiliary posterior."""
    eve_reverse = posterior(eve, prior)
    eve_kernel = product(eve, eve_reverse)
    aux_kernel = product(auxiliary, posterior(auxiliary, prior))
    eve_slope = eve_kernel[1][1] - eve_kernel[0][1]
    aux_slope = aux_kernel[1][1] - aux_kernel[0][1]
    assert 0 <= aux_slope <= eve_slope
    weight = aux_slope / eve_slope if eve_slope else F(0)
    sim = [[weight*a + (1-weight)*p for a, p in zip(row, prior)]
           for row in eve_reverse]
    assert product(eve, sim) == aux_kernel
    return sim, eve_slope, aux_slope


def pgr_control():
    zero, one = F(0), F(1)
    eve = [[F(1,2), zero, F(1,2)], [zero, F(1,2), F(1,2)]]
    auxiliary = [[F(4,5), F(1,5)], [F(1,5), F(4,5)]]
    prior = [F(1,2), F(1,2)]
    latent_to_y = [[F(7,9), F(2,9)], [F(2,9), F(7,9)]]
    weights = [[[5, 0, 5], [2, 2, 4]], [[2, 2, 4], [0, 5, 5]]]
    p = {(s, y, z): F(w, 36)
         for s, matrix in enumerate(weights)
         for y, row in enumerate(matrix)
         for z, w in enumerate(row) if w}
    sim_latent, eve_slope, aux_slope = resampling(eve, auxiliary, prior)
    sim_y = product(sim_latent, latent_to_y)
    certify_zero(p, sim_y)
    flipped = {(y, s, z): weight for (s, y, z), weight in p.items()}
    certify_zero(flipped, sim_y)
    return {"ui": 0, "reverse_ui": 0, "eve_slope": str(eve_slope),
            "auxiliary_slope": str(aux_slope),
            "eve_to_y": [[str(v) for v in row] for row in sim_y]}


def main():
    bits = (0, 1)
    identity = [[F(1), F(0)], [F(0), F(1)]]
    controls = {
        "COPY (shared bit)": {(s, s, s): F(1,2) for s in bits},
        "XOR": {(y ^ z, y, z): F(1,4) for y in bits for z in bits},
        "AND": {(y & z, y, z): F(1,4) for y in bits for z in bits},
    }
    exact = {}
    for name, p in controls.items():
        q = certify_zero(p, identity)
        exact[name] = {"ui": 0, "zero_coupling": [
            [*key, str(weight)] for key, weight in sorted(q.items())]}
    private = {(s, s, z): F(1,4) for s in bits for z in bits}
    sy, sz = marginal(private, (0, 1)), marginal(private, (0, 2))
    assert all(s == y for s, y in sy)  # Every feasible Q has Y=S.
    assert sz == {(s, z): F(1,4) for s in bits for z in bits}
    exact["S=Y independent of Z"] = {"ui": 1, "unique_coupling": [
        [*key, str(weight)] for key, weight in sorted(private.items())]}
    exact["PGR Table 1"] = pgr_control()
    print(json.dumps(exact, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
