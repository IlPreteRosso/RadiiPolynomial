"""Origin and conventions of the numerical input of the Lorenz renormalization example.

Run from any folder with a Python 3 without packages: python3 -I -B verify_data.py
The certificate in Lean does not use this file. It checks the integers themselves.
"""
from fractions import Fraction as Q
from pathlib import Path
import re

here = Path(__file__).resolve().parent
example = here.parents[3] / "RadiiPolynomial/Examples/PowerSeries/LorenzRenormalization"
numbers = (example / "Numbers.lean").read_text(encoding="utf-8")
statement = (example / "Statement.lean").read_text(encoding="utf-8")
paper = (here / "Paper.lean").read_text(encoding="utf-8")

def ints(name):
    body = re.search(r"def " + name + r" : List ℤ :=\s*\[([^\]]*)\]", numbers).group(1)
    return [int(z) for z in body.split(",")]

def decimals(text, name):
    body = re.search(r"def " + name + r" : Fin 10 → ℚ :=\s*!\[([^\]]*)\]", text).group(1)
    return [Q(x.strip()) for x in body.split(",")]

centre = [ints("cA"), ints("cB")]
heads = [decimals(numbers, "aHead"), decimals(numbers, "bHead")]
rows = [[int(z) for z in r.split(",")] for r in
        re.findall(r"#\[(-?\d[^\[\]]*)\]", numbers[numbers.index("def mRows"):])]
lam0 = Q(*map(int, re.search(r"def lam0 : ℚ := (\d+) / 10 \^ (\d+)", numbers).groups()[:1])) / 10**12
assert [len(c) for c in centre] == [17, 17] and [len(r) for r in rows] == [20] * 20

# 1. The origin: Newton's method in double precision on the first 22 coefficients of each series,
#    from the twenty decimals, with series cut at degree 40.
N, n, s, t = 40, 22, 2.2, 0.5
pad = lambda p: (list(p) + [0.0] * N)[:N]
con = lambda c: pad([c])
add = lambda p, q: [a + b for a, b in zip(p, q)]
sm = lambda c, p: [c * a for a in p]
Xp = pad([0.0, 1.0])

def mul(p, q):
    r = [0.0] * N
    for i, a in enumerate(p):
        if a:
            for j in range(N - i):
                r[i + j] += a * q[j]
    return r

def comp(F, u):
    r = con(0.0)
    for c in reversed(F):
        r = mul(r, u); r[0] += c
    return r

def sec(F, u):
    q = con(0.0); d = con(0.0)
    for c in reversed(F):
        d = add(q, mul(u, d)); q = mul(q, u); q[0] += c
    return d

def values(f, g):
    q = con((f[0]**2 - 1) / s); L = sm(-1, comp(f, q)); L2 = mul(L, L)
    pf = add(mul(L2, add(Xp, con(1 / s))), con(-1 / s)); pg = mul(L2, Xp)
    f1 = comp(f, pf); f2 = mul(f1, f1); f3 = sm(1 / t, f2)
    gf3 = comp(g, f3); g1 = comp(g, pg); psi = add(con(-1.0), sm(t, mul(pg, g1)))
    g3 = sm(1 / s, add(mul(psi, psi), con(-1.0))); g4 = comp(f, g3)
    g5 = sm(1 / s, add(mul(g4, g4), con(-1.0)))
    R1 = add(con(-1.0), mul(f2, gf3)); R2 = sm(1 / t, comp(f, g5)[1:] + [0.0])
    return locals()

def column(f, g, V, S, hf, hg):
    dq = con(2 * f[0] * hf[0] / s)
    dL = sm(-1, add(comp(hf, V["q"]), mul(S["q"], dq))); dL2 = sm(2, mul(V["L"], dL))
    dpf = mul(dL2, add(Xp, con(1 / s))); dpg = mul(dL2, Xp)
    df2 = sm(2, mul(V["f1"], add(comp(hf, V["pf"]), mul(S["pf"], dpf))))
    dR1 = add(mul(df2, V["gf3"]), mul(V["f2"], add(comp(hg, V["f3"]), mul(S["f3"], sm(1 / t, df2)))))
    dg1 = add(comp(hg, V["pg"]), mul(S["pg"], dpg))
    dpsi = sm(t, add(mul(dpg, V["g1"]), mul(V["pg"], dg1)))
    dg4 = add(comp(hf, V["g3"]), mul(S["g3"], sm(2 / s, mul(V["psi"], dpsi))))
    dR = add(comp(hf, V["g5"]), mul(S["g5"], sm(2 / s, mul(V["g4"], dg4))))
    dR2 = sm(1 / t, dR[1:] + [0.0])
    return add(mul(dL, f), sm(-1, dR1)), add(mul(dL, g), sm(-1, dR2))

def matrix(f, g, k):
    V = values(f, g)
    S = {a: sec(g if a in ("f3", "pg") else f, V[a]) for a in ("q", "pf", "f3", "pg", "g3", "g5")}
    T = [[0.0] * (2 * k) for _ in range(2 * k)]
    for c in range(2 * k):
        h = [con(0.0), con(0.0)]; h[c // k][c % k] = 1.0
        E = column(f, g, V, S, *h)
        for r in range(2 * k):
            T[r][c] = E[r // k][r % k]
        T[c][c] += V["L"][0]
    return V, T

def inverse(M):
    m = len(M); A = [r[:] + [float(i == j) for j in range(m)] for i, r in enumerate(M)]
    for c in range(m):
        p = max(range(c, m), key=lambda r: abs(A[r][c])); A[c], A[p] = A[p], A[c]
        d = A[c][c]; A[c] = [x / d for x in A[c]]
        for r in range(m):
            if r != c and A[r][c]:
                k = A[r][c]; A[r] = [x - k * y for x, y in zip(A[r], A[c])]
    return [r[m:] for r in A]

f, g = (pad(map(float, h)) for h in heads)
for _ in range(6):
    V, T = matrix(f, g, n)
    l = V["L"][0]
    v = add(sm(l, f), sm(-1, V["R1"]))[:n] + add(sm(l, g), sm(-1, V["R2"]))[:n]
    d = [sum(a * b for a, b in zip(r, v)) for r in inverse(T)]
    f = pad([x - y for x, y in zip(f, d[:n])]); g = pad([x - y for x, y in zip(g, d[n:])])
again = [[round(x * 2**60) for x in h[:17]] for h in (f, g)]
same = sum(a == b for r, q in zip(again, centre) for a, b in zip(r, q))
gap = max(abs(a - b) for r, q in zip(again, centre) for a, b in zip(r, q)) / 2**60
print("centre: equal integers", same, "of 34; largest difference", f"{gap:.1e}")
assert gap < 1e-11
V, T = matrix(f, g, 10)
M = inverse(T)
gap = max(abs(M[i][j] - rows[i][j] / 2**24) for i in range(20) for j in range(20))
print("head matrix: largest difference", f"{gap:.1e}", "in units of the entries")
assert gap < 1e-6
assert abs(V["L"][0] - float(lam0)) < 1e-11
print("scale: the approximation of lam agrees to 1e-11")

# 2. The twenty decimals are the first ten coefficients of the two centres, rounded to 8 places.
scaled = [[Q(z, 2**60) for z in c] for c in centre]
assert all(abs(scaled[i][k] - heads[i][k]) <= Q(1, 2 * 10**8) for i in range(2) for k in range(10))
dist = sum(abs(scaled[i][k] - (heads[i][k] if k < 10 else 0)) for i in range(2) for k in range(17))
print("distance of the centre from the twenty decimals:", f"{float(dist):.2e}")
assert dist < Q(1, 20000)

# 3. The definitions of the claim are the same text in the example and in the reader file.
def definition(text, name):
    return re.search(r"^def " + name + r"\b.*?(?=\n\n)", text, re.S | re.M).group(0)

for name in ["s", "t", "aHead", "bHead", "a0", "b0", "err"]:
    assert definition(numbers, name) == definition(paper, name)
for name in ["phi", "psi", "f", "g", "InDomF", "InDomG", "IsScale", "FixedLeft", "FixedRight"]:
    assert definition(statement, name) == definition(paper, name)
print("definitions of the claim: equal text in the example and in Paper.lean")
