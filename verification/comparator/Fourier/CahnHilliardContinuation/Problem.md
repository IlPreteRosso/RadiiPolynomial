# A pinched Cahn–Hilliard continuation chart

Let \(s=(s_1,s_2)\in[-1,1]^2\) and write
\[
  c=\frac{s_2}{10},\qquad
  \beta=41-\frac34(1+s_1)(1-s_2^2).
\]
The image is
\[
  \Lambda=\{(c,\beta): |c|\le\tfrac1{10},\
    \tfrac{79}{2}+150c^2\le\beta\le41\}.
\]
The equation on \(0\le y\le1\) is
\[
  f''(y)+\beta(f(y)-f(y)^3-c)=0,
  \qquad f'(0)=f'(1)=0.
\]

Use real arrays \(u_{k,n,m}\) on \(\mathbb Z^3\) that are even in each
index and have finite norm \(\sum_{k,n,m}|u_{k,n,m}|\). The physical
profile at \(s\) is the real part of the absolutely convergent series
\[
  \sum_{k,n,m} u_{k,n,m} e^{ik\pi y}
    e^{in\arccos s_1} e^{im\arccos s_2}.
\]
The supplied center stores nonnegative indices \(0\le k\le20\),
\(0\le n,m\le24\). Store \(k\) fastest, then \(n\), then \(m\).
Each hexadecimal word encodes the exact dyadic value of a finite
binary64 number. Extend the arrays by independent sign reflection
and by zero off the indicated box. The supplied head inverse uses
the same parameter box and spatial rows and columns \(0,\ldots,20\).
Its output row is the fastest index, followed by its input column,
then \(n\) and \(m\).

Prove that one coefficient family \(u\) in the open ball of radius
\(0.0000411693\) about this center yields a \(C^2\) solution of the
equation with both derivative boundary conditions at every physical
parameter in \(\Lambda\). For each such parameter, use a point \(s\)
in the square mapping to it. Show that the integral of the profile on
\([0,1]\) differs from the center profile's integral at the same \(s\)
by at most \(0.0000411693\).

The parameters and the spatial cutoff are from §4.1, equations
(54)–(57), Figures 6–7. These data use a regenerated parameter order
24 on both axes. The paper uses order 16, so the radius above refers
to the supplied order-24 center. [Breden and Hénot, *Efficient Rigorous
Continuation via Chebyshev Series Expansion I*](https://arxiv.org/html/2609.22689v1#S4.SS1).
