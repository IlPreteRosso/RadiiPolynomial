# The checked continuation and physical return

The finite signed convolution evaluates the ten raw rows at the actual regenerated center. The returned head multiplies the signed polynomials by the finite inverse before any absolute value bound. The outer inverse of the time derivative returns the position, velocity and inverse-distance rows in their state order. The signed derivative columns and tail give the defect bound \(7/10\). The returned center residual is less than \(10^{-8}\), and the returned derivative variation on the radius \(10^{-6}\) ball is bounded by \(105000\|x-y\|\). The radial theorem gives a witness in the open validation ball of radius \(10^{-6}\). The sharper error bound for this witness is \(1/19{,}500{,}000\).

The 286-row time head is a finite free module over the parameter coefficient algebra. The center defect makes the closed derivative surjective by the Neumann argument. The head split lifts each constant basis vector through that derivative. Linearity over the parameter algebra then gives surjectivity of the finite return on the entire head. A surjective endomorphism of this finite free module over a commutative algebra is injective by the Orzech property. In the tail, each returned row is a reordered raw row multiplied by the inverse of the nonzero time-derivative symbol. Together these facts identify the zero of the returned map with a zero of every raw recurrence row. Local uniqueness in the coefficient and fibre balls then identifies the endpoint coefficients of the same witness. [`raw_zero_iff_validatedStep`](../../../RadiiPolynomial/Examples/Marchal/Proof/Derivative/RawStepEquivalence.lean)

Parameter evaluation commutes with the marked Fourier operations and the recovered time derivative. Its real realization satisfies the lifted trajectory equations. The difference \(w^{-2}-D\) has derivative \(2\alpha w^{-3}\) in the lifted equations, with \(D\) the squared physical distance. Integrating that derivative over a period gives zero, so positivity of \(w\) forces \(\alpha=0\). The distance normalization at time zero then gives \(w^{-2}=D\). The bound \(w>9/50\) gives the positive inverse distance. In the first acceleration equation the mean of \(u_1\) is zero, the velocity terms integrate to zero, and the two translated force terms cancel upon integration. Hence \(\beta=0\). Rescaling the vertical coordinate now gives the physical rotating equations. [`RotatingFibre.inverseDistance`](../../../RadiiPolynomial/Examples/Marchal/Proof/Derivative/PhysicalTrajectoryODE.lean)

At \(\Omega=1\), the explicit Lagrange coefficients solve the evaluated raw equation and belong to the isolating fibre ball. The same return and uniqueness identify them as the selected fibre. The bound on the derivative of the coefficient error with respect to \(\cos\theta\), combined with the center's divided amplitude polynomial and its Bernstein bounds, proves \(a(\theta)\ge(573/500)(1-\Omega)\). This also permits vertical rescaling at the endpoint, where the amplitude vanishes.

The [physical-path corollary](../../../RadiiPolynomial/Examples/Marchal/PhysicalPath.lean) gives continuity in physical frequency along the same certified branch. Let \(h(\Omega)\) be its nonnegative vertical position at time zero and \(c\) the regenerated center. The corollary gives \(h(1)=0\) and
\[
\frac{573}{500}(1-\Omega)\le h(\Omega)^2
\le 2\left(\frac{3}{500}+20^2\|c\|\right)(1-\Omega).
\]
For \(\Omega<1\), nonnegativity and the lower bound yield
\[
\frac{h(\Omega)-h(1)}{\Omega-1}
=-\frac{h(\Omega)}{1-\Omega}
\le -\sqrt{\frac{573}{500}}\,(1-\Omega)^{-1/2}.
\]
The right side tends to \(-\infty\) as \(\Omega\uparrow1\), so this height has no finite left derivative at \(1\).

At frequency zero, reflection of the auxiliary \(\beta\) and the transverse position and velocity lanes (rows 1, 3, and 6) preserves the raw fibre equation. Its displacement of the marked center is less than \(10^{-15}\). The tighter root bound then places the reflected root in the original uniqueness ball. Fibre uniqueness forces the transverse position and velocity to vanish. The signed polynomial bound gives positive height and a strict area-rate sign on the open first lobe. On that interval \(z>0\) and \(y\dot z-z\dot y<0\), so \((y/z)'=(z\dot y-y\dot z)/z^2>0\). This gives injectivity on the open lobe. The time reflection and half-period relations give the second lobe and identify their common point. At the crossing, the nonzero speeds and the phase relations give a nonzero tangent determinant. These checks use the same coefficient root and its error bound.
