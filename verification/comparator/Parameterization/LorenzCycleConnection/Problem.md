# The AB-to-AAB Lorenz connection

At the classical parameters \((10,28,8/3)\), write the Lorenz vector field as
\[
f(x,y,z)=\bigl(10(y-x),\,x(28-z)-y,\,xy-(8/3)z\bigr).
\]
The problem is to prove that there exists a real solution \(\gamma\colon\mathbb R\to\mathbb R^3\) of \(\gamma'=f(\gamma)\), defined for every real time, with the marked AB cycle as its backward asymptote and the marked AAB cycle as its forward asymptote. The two cycles must be nonconstant periodic solutions of the same equation, and they must differ even after a time translation.

The cycles are specified by open balls about the two supplied Fourier centers. The state has complex scalar slots for the frequency and Floquet exponent and two signed Fourier levels with joint weighted \(\ell^1\) norm. The coefficient weight at mode \(k\) is \(1.03^{|k|}\) and each scalar slot has unit weight. The two radii are \(22/10^{15}\) for AB and \(6/10^{13}\) for AAB. The physical cycles \(p_-\) and \(p_+\) are the real parts of the level-zero Fourier syntheses, evaluated at phase \(\omega t\), where \(\omega\) is the real part of the corresponding frequency slot. For each cycle, \(2\pi/\omega\) is a period.

The asymptotic phases \(\alpha,\beta\) and flight duration \(L\) lie in three open real intervals of radius \(10^{-7}\), centered respectively at
\[
0.45151773816024476,\qquad 0.4853222143249178,\qquad 2.369116089087878.
\]
The proof obtains these intervals by projecting the open, maximum-norm shooting ball of radius \(10^{-5}\) onto its three physical parameters. Their scale factor is \(1/100\). The other 480 coordinates locate the 160 shooting nodes used to construct the orbit. The required limits are
\[
\lim_{t\to-\infty}\bigl(\gamma(t)-p_-(t+\alpha)\bigr)=0,\qquad
\lim_{t\to+\infty}\bigl(\gamma(t)-p_+(t-L+\beta)\bigr)=0.
\]
The same trajectory passes through the entry box at time zero and the exit box at time \(L\). The three factors in each box are closed intervals for \((x,y,z)\), in that order:
\[
\begin{aligned}
\gamma(0)&\in[1.340,1.341]\times[2.351,2.352]\times[16.156,16.158],\\
\gamma(L)&\in[-2.023,-2.022]\times[-3.390,-3.389]\times[15.490,15.491].
\end{aligned}
\]
These spatial marks locate the finite flight in an autonomous equation that otherwise permits a common shift of the time origin. The Lean goal retains both Fourier centers, the three parameter intervals, the physical boxes, the differential equations and both limits. [Paper.lean](Paper.lean).

The \(10^{-7}\) bounds are on the three parameters of this marked solution. The spatial enclosures can contain more than one point of a trajectory and give separate bounds on its positions at the selected times.

## Source and regenerated enclosure

This is the ordered pair in connection I from §5.1 and Figure 5 (upper left) of the published article. The corresponding preprint locator is §4.1, Theorems 4.1–4.2 and Figure 5. [Published article](https://www.aimsciences.org/article/doi/10.3934/jcd.2025003) · [Preprint](https://arxiv.org/abs/2405.12446v1).

The supplied centers were regenerated from the AB and AAB cycle codes, seeded using Viswanath's section data at \(z=27\). The finite enclosures use Fourier modes \(|k|\le100\) for the cycle centers, approximate chart coefficients of Taylor orders \(0\) through \(22\), and 160 forward initial-value segments. The sampled finite inverses used to bound chart coefficients reach Taylor order \(60\) for AB and \(8\) for AAB. The article validates four Chebyshev arcs for the finite flight. AB and AAB name the two regenerated coefficient centers. The conclusion identifies the cycles by their enclosures and the trajectory by its Lorenz equation and its two asymptotic phases. [Frozen input manifest](DataManifest.json).

The displayed periods give periodicity witnesses. Minimal periods, a uniqueness or transversality theorem for the connection, a convergence rate, Floquet exponent conclusions, and a symbolic itinerary are separate claims beyond this reader statement.
