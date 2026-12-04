"""Exact finite checks of displayed identities; not an asymptotic proof.

Run: python review/mean_response_algebra_check.py
Only SymPy polynomial arithmetic is used.  No Lean build is run here.
"""
import json
from pathlib import Path

import sympy as sp


checks = []


def check(name, expression):
    residual = sp.expand(expression)
    passed = residual == 0
    checks.append({"name": name, "exact_zero": passed})
    if not passed:
        raise AssertionError((name, residual))


for n in (3, 4, 5):
    pin = sp.Symbol("omega_squared", positive=True)
    q = [[sp.Symbol(f"q{i}_{c}") for c in range(2)] for i in range(n)]
    p = [[sp.Symbol(f"p{i}_{c}") for c in range(2)] for i in range(n)]
    # Arbitrary fixed nonconstant, signed rational weights exercise index shifts.
    a = [sp.Rational((-1)**i * (i + 1), i + 2) for i in range(n)]
    da = [a[(i + 1) % n] - a[i] for i in range(n)]
    back_da = [a[(i - 1) % n] - a[i] for i in range(n)]
    b = [[q[i][c] - q[(i - 1) % n][c] for c in range(2)] for i in range(n)]
    r = [b[(i + 1) % n] for i in range(n)]

    def dot(x, y):
        return sum(x[c] * y[c] for c in range(2))

    def pair(field, d, weight):
        return sum(weight[i] * dot(field[i], field[(i + d) % n]) for i in range(n)) / n

    def generator(f):
        f = sp.expand(f)
        elastic = sum(
            p[i][c] * sp.diff(f, q[i][c])
            + (q[(i + 1) % n][c] + q[(i - 1) % n][c]
               - (2 + pin) * q[i][c]) * sp.diff(f, p[i][c])
            for i in range(n) for c in range(2)
        )
        noise = 0
        for i in range(n):
            first = p[i][1] * sp.diff(f, p[i][0]) - p[i][0] * sp.diff(f, p[i][1])
            second = p[i][1] * sp.diff(first, p[i][0]) - p[i][0] * sp.diff(first, p[i][1])
            noise += second / 4
        return sp.expand(elastic + noise)

    for d in (-1, 0, 1, 2):
        v = sum(a[i] * (
            (dot(q[i], p[(i+d) % n]) + dot(p[i], q[(i+d) % n])) / 2
            + dot(q[i], q[(i+d) % n]) / 8
        ) for i in range(n)) / n
        rv = (pair(q, d+1, da) + pair(q, d-1, back_da)) / 2
        check(f"N={n},d={d}: virial-generator", generator(v)
              - pair(p, d, a) - pair(q, d+1, a) - pair(q, d-1, a)
              + (2+pin)*pair(q, d, a) - rv)

        if d % n:
            h = sum(a[i] * (
                dot(p[i], p[(i+d) % n]) + pin*dot(q[i], q[(i+d) % n])
                + dot(b[i], b[(i+d) % n])
            ) for i in range(n)) / (2*n)
            rh = -sum(da[i] * (
                dot(p[i], r[(i+d) % n]) + dot(r[i], p[(i+d) % n])
            ) for i in range(n)) / (2*n)
            check(f"N={n},d={d}: cross-energy-generator", generator(h)
                  + pair(p, d, a)/4 - rh)

    e = sum(a[i] * (dot(p[i], p[i]) + pin*dot(q[i], q[i])
                    + dot(b[i], b[i])) for i in range(n)) / (2*n)
    u = sum(a[i] * (dot(p[i], p[i]) - pin*dot(q[i], q[i])
                    + dot(r[i], r[(i-1) % n])) for i in range(n)) / n
    check(f"N={n}: weighted-energy", 2*e - pair(p,0,a)
          - (2+pin)*pair(q,0,a) + 2*pair(q,1,a)
          - pair(q,0,da) + 2*pair(q,1,da))
    check(f"N={n}: weighted-u", u - pair(p,0,a)
          + (pin+1)*pair(q,0,a) - 2*pair(q,1,a) + pair(q,2,a)
          - pair(q,1,da) + pair(q,2,da))

chi = sp.Symbol("chi", positive=True)
a_omega = chi + 1/chi
omega2 = a_omega - 2
g = lambda d: chi**abs(d)/(1/chi-chi)
check("Green energy coefficient", sp.cancel((1+a_omega*g(0)-2*g(1))/2 - 1))
check("Green transport coefficient", sp.cancel(
    1-(omega2+1)*g(0)+2*g(1)-g(2)-chi))

result = {"scope": "Exact finite polynomial identity checks only; not a general proof or Lean replay",
          "number_of_checks": len(checks), "all_exact_zero": all(c["exact_zero"] for c in checks),
          "checks": checks}
output = Path(__file__).with_name("mean_response_algebra_results.json")
output.write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({k: result[k] for k in ("number_of_checks", "all_exact_zero")}))
