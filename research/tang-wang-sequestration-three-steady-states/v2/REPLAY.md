# Exact arithmetic checks

Use Python 3.14.4 and the standard library from the extracted archive.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/stage3_inflection.py | cmp - data/stage3-inflection.json
nice -n 10 python3 -I -B code/order_five_jets.py | cmp - data/stage2-order-five-jet.json
nice -n 10 python3 -I -B code/redteam3_exact.py | cmp - data/independent-exact.json
```

The first program checks eight polynomial identities and expands the
normalized mass-action equations at 720 positive rational inputs. In 668
cases where the quadratic coefficient vanishes at a positive terminal
outflow, the cubic coefficient in the signed terminal flux is positive.
The five-species program reproduces a 669-monomial coefficient certificate.
The independent checker uses unscaled rational positive anchors. It checks
5,328 exact prefixes, including 424 positive outflow choices yielding
vanishing quadratic coefficients, plus 8,100 mixing points and 900 exact
zero crossings of the normalized mixing coefficient. It also checks
fixed-rate examples with three simple roots and with a double and a simple root.

These calculations cross-check the algebra. The paper's induction and
analytic arguments establish the universal result. Human specialist review
and Lean formalization remain pending.
