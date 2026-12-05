# The validated connection

For each cycle, the first Fourier level solves the periodic Lorenz equation and the second solves the equation for a Floquet direction. The state includes the unknown frequency and exponent. Two explicit scalar functionals fix phase and normal scale. The proof uses the 1,208-dimensional Fourier head together with a diagonal tail inverse. The exact finite residual and derivative checks and the signed tail bounds give actual zeros in the prescribed weighted balls. Uniqueness and conjugate reflection give real-valued motions. The nonzero first harmonic identifies the least period of each cycle. The least periods differ, so the cycles are distinct.

At each Taylor order \(n\ge2\) the unknown chart coefficient solves a forced Fourier equation with operator
\[
\omega\partial_\theta+n\lambda-Df(p(\theta)).
\]
The order-zero and order-one coefficients come from the checked cycles and Floquet directions. Sampled finite inverses and a diagonal tail give the bounded returns. Shifting \(n\lambda\) transfers the bounds across the intermediate orders. For sufficiently large \(n\), a direct bound gives the whole remaining tail. Signed convolution verifies the polynomial residual through order 44 and the recurrence closes the infinite chart error. This yields both the invariant-manifold equation and uniform bounds on the chart traces and their phase derivatives.

In the flight problem, a row equates a node with the endpoint of the preceding short Lorenz trajectory. The first and last boundary rows use the unstable AB chart at normal coordinate \(-1\) and the stable AAB chart at \(+1\). The forward flow and its variation are enclosed by exact outward-rounded Taylor recurrences from the node and step boxes. The real 483-dimensional finite correction uses the actual inverse proposal. The signed defect and the two chart errors give the self-map and contraction inequalities in the stated box.

The trace error bounds compare each actual chart to its frozen boundary function, on its phase box with the spatial supremum norm.

| Boundary | Value error | Phase-derivative error |
| --- | ---: | ---: |
| AB unstable | \(1002/10^{12}\) | \(1343/10^{10}\) |
| AAB stable | \(751/10^{12}\) | \(544/10^{10}\) |

In the normalized shooting coordinates the returned center residual is at most \(3/500000\) and the correction step is \(1/5\)-Lipschitz. Their sum in the self-map test at radius \(10^{-5}\) is \(8\cdot 10^{-6}\). The pairwise contraction bound on a positive-radius ball implies that the square finite-dimensional linear return is injective, which detects zeros of the unpreconditioned matching equations.

The matching zero joins all 160 verified short trajectories. The left and right half-lines come from chart invariance and the signs of the two Floquet exponents. The normalized normal coordinates decay exponentially outside the finite flight. At time zero the joined trajectory reads the unstable chart trace at the certified phase. At the full flight time it reads the stable chart trace at the other phase, by the final shooting row. Each endpoint derivative is the same Lorenz vector field applied to the matched value, giving the differential equation through the joins. The half-line formulas give the two phase-specific limits.

For each boundary, evaluate the reference trace on its wide phase interval and add the value allowance in the table. The finite check in `Proof/Shooting/PhysicalAnchors.lean` then puts each coordinate of the true trace in the corresponding closed box of [Problem.md](Problem.md). This uses the full final arc at the exit. The last stored node is its initial state. The phase and duration bounds come from the last three coordinates of the open shooting ball after rescaling by \(1/100\). Together these estimates mark both positions and the three real parameters of the same physical witness.

[Lean proof](Solution.lean) · [Problem](Problem.md) · [Frozen data and decoder](DataManifest.json).
