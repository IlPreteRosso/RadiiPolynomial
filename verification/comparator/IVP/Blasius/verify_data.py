"""Origin and conventions of the numerical input of the Blasius example.

Run from any folder with a Python 3 without packages: python3 -I -B verify_data.py
The certificate in Lean does not use this file. It checks the 63 integers themselves.
"""
from fractions import Fraction as Q
from math import comb, cos, fsum, pi
from pathlib import Path
import re

here = Path(__file__).resolve().parent
example = here.parents[3] / "RadiiPolynomial/Examples/IVP/Chebyshev/Blasius"
numbers = (example / "Numbers.lean").read_text(encoding="utf-8")
statement = (example / "Statement.lean").read_text(encoding="utf-8")
certificate = (example / "Certificate.lean").read_text(encoding="utf-8")
analytic = (example / "Analytic.lean").read_text(encoding="utf-8")
paper = (here / "Paper.lean").read_text(encoding="utf-8")

N, scale = 20, 2**60
stored = [[int(z) for z in body.split(",")] for body in
          re.findall(r"def centreNum. : Array ℤ :=\s*#\[([^\]]*)\]", numbers)]
assert [len(row) for row in stored] == [N + 1] * 3

# 1. The origin: the truncated power series of F at 128 Gauss-Chebyshev nodes, double precision.
K, M = 140, 128
c = [1.0]
for k in range(1, K):
    c.append(-sum(c[i] * c[k - 1 - i] / ((3 * i + 1) * (3 * i + 2)) for i in range(k)) / (3 * k))

def jet(x, i):
    return fsum(c[k] * [x**(3 * k + 2) / ((3 * k + 1) * (3 * k + 2)), x**(3 * k + 1) / (3 * k + 1),
                        x**(3 * k)][i] for k in range(K))

def proposal(i):
    v = [jet(1.25 * (1 + cos(pi * (j + .5) / M)), i) for j in range(M)]
    return [round(Q(fsum(v[j] * cos(pi * n * (j + .5) / M) for j in range(M)) / M) * scale)
            for n in range(N + 1)]

again = [proposal(i) for i in range(3)]
same = sum(a == b for r, s in zip(again, stored) for a, b in zip(r, s))
print("floating-point recipe: equal integers", same, "of", 3 * (N + 1))

# 2. The same coefficients in exact arithmetic from the truncated series, by another route:
#    x = 5/4 (1 + cos θ) gives x^n = sum over |j| <= n of (5/8)^n binom(2n, n+j) e^(ijθ).
e = [Q(1)]
for k in range(1, K):
    s = sum(e[i] * e[k - 1 - i] / ((3 * i + 1) * (3 * i + 2)) for i in range(k))
    e.append(Q(round(-s / (3 * k) * 2**700), 2**700))

def laurent(monomials, j):
    return sum(q * Q(5, 8)**n * comb(2 * n, n + j) for n, q in monomials if j <= n)

series = [[(3 * k + 2, e[k] / ((3 * k + 1) * (3 * k + 2))) for k in range(K)],
          [(3 * k + 1, e[k] / (3 * k + 1)) for k in range(K)],
          [(3 * k, e[k]) for k in range(K)]]
exact = [[laurent(m, j) for j in range(N + 1)] for m in series]
gap = max(abs(z - scale * a) for r, s in zip(stored, exact) for z, a in zip(r, s))
print("largest distance from the exact series coefficients, in units of 2^-60:", float(gap))
assert gap < 2**10

# 3. The convention: the stored number is the coefficient of e^(ikθ), that is a_k in a_0 + 2 Σ a_k T_k.
assert [laurent([(1, Q(1))], j) for j in range(2)] == [Q(5, 4), Q(5, 8)]
assert "if k = 0 then 5 / 4 else 5 / 8" in certificate
print("undoubled rows: x = 5/4 + 5/4 t has the row [5/4, 5/8]")

# 4. The numbers of the paper are the same in the example and in the reader file.
def fractions(text):
    body = re.search(r"def p : Fin 13 → ℚ :=\s*!\[([^\]]*)\]", text).group(1)
    return [Q(x.replace(" ", "")) for x in body.split(",")]

def body(text, name):
    return re.search(r"^def " + name + r"\b.*?(?=\n\n)", text, re.S | re.M).group(0)

p = fractions(numbers)
assert len(p) == 13 and p == fractions(paper)
for name in ["xEnd", "errF", "errDF", "errDDF"]:
    assert body(numbers, name) == body(paper, name)
for name in ["I", "P", "F0", "IsBlasiusSolution"]:
    assert body(statement, name) == body(paper, name)
print("definitions of the claim: equal text in the example and in Paper.lean")

# 5. The affine change of time maps [0, 5/2] onto [-1, 1], and its row gives the inverse map.
assert "4 / 5 * x - 1" in analytic
assert [Q(4, 5) * x - 1 for x in (0, Q(5, 2))] == [-1, 1]
assert [Q(5, 4) + 2 * Q(5, 8) * t for t in (-1, 1)] == [0, Q(5, 2)]
print("time: t = 4/5 x - 1 on [0, 5/2], x = 5/4 + 5/4 t on [-1, 1]")
