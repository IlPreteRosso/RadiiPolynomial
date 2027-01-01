# RadiiPolynomial library guide

The [README](../README.md) states the Example 8.1 problem and result. The [new-problem guide](new-problem.md) gives the exact public imports and the data and checks for each route. This guide explains how the model, numerical descriptions and physical conclusions fit together.
The section [What else the library holds, and what the examples prove](#what-else-the-library-holds-and-what-the-examples-prove) collects the constructions and final statements of examples.

## From a finite description to a physical conclusion

The finite input is evidence about an exact map, not the exact map itself. A validator interprets the selected centre, return and bounds in the state norm, including a proved tail. A fixed-point theorem gives a returned zero in an invariant set. A detector proves the raw equation; a realization maps that witness to the physical problem. Each step has its own hypothesis and source. A finite-dimensional projected equation is not automatically the full infinite equation.

For Example 8.1, `IVP.HeadData.forTaylor` constructs the finite comparison from the polynomial and centre, and `IVP.HeadData.taylorInverseColumns` constructs a return candidate. `IVP.TaylorCertQ.Checks` still checks the actual residual, finite defect, kernel-column and derivative caps, positive radius and strict margin. `IVP.TaylorCertQ.certify` supplies a unique returned zero and the raw-row equivalence. `Example81.Cert.xTilde_rows` uses this for the selected `xTilde`; `IVP.x_analytic_isBallSolution_of_rows` and `IVP.IsBallSolution.eqOn` provide the solution and its stated competitor uniqueness. The two examples are connected by these declarations, not by assuming that a numerical array is a proof.

The generic local radii-polynomial theorem remains `RadiiPolynomial.general_radii_polynomial_theorem`. For a step with a complete nonempty invariant set and a separate comparison region, `RadiiPolynomial.exists_solution_of_mapsTo` consumes directional raw detection; `exists_solution_of_closedBall` and `exists_solution_of_ball_contraction` are ball constructors. A target solution is unique only with target competitor coverage, an inverse transport, or a separate physical uniqueness proof. See [validation and transport](new-problem.md#validation-and-physical-transport).

## When does the defect bound also prove injectivity?

Let $A,S:Y\to X$ and $L:X\to Y$ be bounded linear maps with $X$ complete.
The bound $\|I-AL\|<1$ makes $A$ onto. Suppose $S$ is injective and
$V=\operatorname{ran}(A-S)$ is finite-dimensional. Both $A$ and $S$ take
$A^{-1}(V)$ into $V$. There $S$ is injective and $A$ is onto, so the
dimensions agree. The restriction of $A$ is therefore injective. Its
domain contains the whole kernel of $A$.

Use [the finite-rank theorem](../RadiiPolynomial/Analysis/Norm/FiniteRankReturn.lean)
or, for a weighted coefficient state, supply the exceptional rows to
[`lpOneAlg.injective_of_tail_eq_of_norm_id_sub_comp_lt_one`](../RadiiPolynomial/Analysis/SequenceSpace/WeightedL1/FiniteRows.lean).
The [exponential Fourier certificate](../RadiiPolynomial/Examples/Fourier/Exponential/Certificate.lean)
takes $S=-I$, checks agreement off the 21 central modes and reuses its $Z_0$ estimate.
This eliminates a separate head defect calculation. Without a comparison
hypothesis the inference can fail. The left shift after the right shift
on one-sided sequences gives the identity, yet the left shift kills the constant mode.

## How accurately must a linear correction act?

Let the state space be complete. Let $M$ be a bounded linear map on states and $B$
a bounded linear map from loads to states. Suppose the original rows for a state $x$
and a load $f$ are equivalent to $M x = B f$.
Supply $\|I-M\|\le q<1$ and $\|B\|\le L$ to [Response.solve](../RadiiPolynomial/Core/Response.lean).
It gives invertibility of $M$, the equivalence with $x=Gf$ for $G=M^{-1}B$,
and $\|G\|\le L/(1-q)$. This retains the cost of the **combined** forcing map.
The [Lorenz chart](../RadiiPolynomial/Examples/Parameterization/LorenzCycleConnection/Proof/Chart/ShiftedReturn.lean)
uses it at sampled Taylor orders and after shifting order. The chart supplies the row identity.

If $G$ has dense range, the relative test $\|(G-B)f\|\le q\|Gf\|$ for every $f$
is precisely the state defect bound $\|I-M\|\le q$.
Conversely, given linear maps $G$ and $B$ with $G$ of dense range in a complete
state space, the relative bound with $0\le q<1$ holds exactly when a continuous
linear automorphism $M$ satisfies $MG=B$ and $\|I-M\|\le q$. This $M$ is unique. The construction extends $Gf\mapsto Gf-Bf$
by continuity and subtracts it from the identity. The load space in this direction
only needs a vector space structure. For the classical factorization on the range see
[Embry's theorem as stated by Moslehian, Kian and Xu, §2](https://arxiv.org/pdf/1904.08680#page=4).
Density and the strict Neumann bound give the full-space conclusion.
The solve itself requires no density. If responses stay in a proper closed
subspace, as with fixed initial data, the relative statements do not apply
on the ambient space. These linear results alone do not certify a nonlinear
step or an enclosure about a nonzero centre.

At the [exponential Fourier solution](../RadiiPolynomial/Examples/Fourier/Exponential/Response.lean),
linearizing the **symmetrized coefficient equation** gives $D x=\Lambda f$
with $\Lambda_k=1/(1+k^2)$. For an odd load the solution is $x=-\Lambda f$.
Applying the injective approximate inverse $A$ gives $M=AD$ and $B=A\Lambda$.
The exact response has norm at most $34$, and $B$ has relative error at most $13/500$.
Keeping the 21 central modes of $Bf$ before solving gives absolute operator error
at most $1/118$, yet every strict uniform relative bound fails. A direct check
uses the load $e_{11}$. The projection kills $B e_{11}$ while $G e_{11}$ is
nonzero since $DG=\Lambda$ and $\Lambda$ is injective. The same obstruction
applies to any approximation with a nonzero kernel.
See the [linear response challenge](../verification/comparator/Fourier/ExponentialResponse/README.md)
for the order of operations and the competing error measures.

## Families and numerical routes

| Family | Exact mathematical data and caller obligations | Public route |
|---|---|---|
| Finite real/complex polynomial | Polynomial, `FiniteNewton` centre and return, radius, signed finite checks | `Certification.FinitePolynomial.Exact`; `FinitePolynomialTest.enclosure` or `.existsUnique` |
| Real polynomial with interval right-hand side | Polynomial, rational endpoint box, actual `Contains` input, proposal/radius and successful interval check | `Certification.FinitePolynomial.Validate`; optional `DyadicBox` |
| One solution for each parameter value | At each parameter, a solution in the open ball that is the only one in the closed ball, and a local solution curve (from an invertible state derivative); a polygon of centres, one radius for each interval | `Analysis.Calculus.LocalBranch`; `LocalBranch.polygon`, `LocalBranch.LocalRoot.of_isInvertible` |
| Series of exponentials $\sum h_p e^{z_p x}$ on a half line or an interval | The coefficients and exponents, a sign of $\operatorname{Re} z_p$ where it is needed, weighted absolute sums at one or two points, and for a product the law $z_{p+q} = y_p + z_q$ | `Analysis.Calculus.ExponentialSeries`; `hasDerivAt_tsum_exp_of_re_nonpos`, `tendsto_tsum_exp_atTop`, `hasSum_addRingConvolution_mul_exp` |
| Natural-index power series | Polynomial/forcing and `SeriesNewton`, weight, head support, nonzero tail symbol and computed bound | `Certification.PowerSeries.PolynomialZero`; `SeriesPolynomialTest.existsUnique`, `.root_spec`, `.observe` |
| Taylor IVP | Polynomial vector field, anchor, weight, finite return/comparison and checks; raw rows and physical trajectory class | `Certification.IVP.Taylor`; `IVP.TaylorCertQ.certify` and Taylor analytic module |
| Chebyshev IVP | The same finite data format but Chebyshev rows, boundary at −1, comparison/leakage and evaluation bounds | `Certification.IVP.Chebyshev`; `ChebCertQ.ofHead` for the numbers and the radius, `data.certifyK`, `data.oneSidedRootEquiv` and Chebyshev analytic module |
| Finite polynomial product | Symmetric recurrence with $c_0=0$ and nonzero forward coefficients | [Recurrence](recurrence.md), `Recurrence.polyBasis` and `Linearization.coeff_eq_repr` |
| Weighted recurrence products | $c_0=0$, nonzero forward steps, positive weights and an absolute column estimate, or a sign criterion with both weight laws | [Product construction](recurrence.md#the-exact-test-for-series), `Recurrence.product_bound_iff`, `Model.ofColumnBound`, `Model.ofNonnegative`, `Model.ofRow`, `Model.ofParity`, `Model.ofComparison` |
| Generic algebra operations on recurrence series | Chosen model and its elements, retained through evaluation. For interval realization also supply $c_0=0$, $c_n\le 1/2$ and $w_n\ge 1$ | [Model.Series](recurrence.md#keep-the-selected-product-through-polynomial-evaluation), `Model.realize`, `Model.eval` and `IsProduct.observe` |
| Weighted observation | Exact finite head and weighted tail budget. Positive weights for a bounded linear observation. Nondecreasing weights at least one for the Chebyshev integral | [Least radius](series-observations.md#what-if-the-tail-budget-is-weighted), `WeightedBasis.observation_enclosure` and `observation_radius_le`, `ChebyshevIntegral.weighted_error_le` |
| Coordinate division | Given product, $c_0=0$, nondecreasing $c_n\le1/2$, $c_n\to b$, weight $\nu^n$ with $\nu\ge1$ and $K\ge0$ | [Sharp price](recurrence.md#why-the-operator-has-its-own-test), `IsProduct.hasBoundedDivision_iff` and `CoordinateSquare.exists_unique` |
| Ordinary Chebyshev integral | Coefficients multiplying each $T_n$ once, a finite head and an absolute tail budget | [Series observations](series-observations.md), `ChebyshevIntegral.error_le` and `error_le_iff` |
| Legendre to symmetric Laurent | A weight dominating the geometric column bound at the target radius | [Change of representation](series-observations.md#changing-coordinates-before-observation), `CrossGeometry.legendreToChebyshev` |
| Stored Chebyshev row against a given polynomial on $[-1, 1]$ | The rational row (undoubled: $a_0 + 2\sum a_k T_k$), the polynomial as a `CompPoly` in stored rows, and one exact rational inequality for the mass of the difference | `Analysis.SequenceSpace.Chebyshev.FiniteRow`; `abs_chebSum_sub_evalBanach_le`; used in `Examples/IVP/Chebyshev/Blasius` |
| Quadratic Fourier Hilbert state | Symbol and forcing, head operator, tail, signed residual/derivative and curvature bounds; detection and realization | `Applications.Fourier.Quadratic`; `Fourier.Quadratic.exists_rawF_enclosure` |
| Finite marked tables | Unit and atom-product columns, interpretation, norm and actual numerical bounds | `Analysis.NormedAlgebra.FiniteTable`; `RadiiPolynomial.FiniteTable.exactDecoder` |

Exact `CompPoly.ExactDecoder` and relational `CompPoly.Ops.Relates` derive expression-level laws from primitive operations. Neither an exact decoder nor an interval enclosure automatically provides a norm bound, a root or a physical uniqueness statement. The interval route has successful exact-endpoint and eight-bit examples and a rejected two-bit coarse check; the failure is for those computed bounds, not a proof of nonexistence.

## E. The coefficient spaces in more detail

A weight-bounded family of atom values determines a bounded linear map ([LinearLift](../RadiiPolynomial/Analysis/SequenceSpace/WeightedL1/LinearLift.lean)). If the family also preserves the unit and multiplication it determines an algebra map ([UniversalProperty](../RadiiPolynomial/Analysis/SequenceSpace/WeightedL1/UniversalProperty.lean)). The lift `lpOneAlg.liftCLM` has norm at most $C$ (`lpOneAlg.norm_liftCLM_le`). Maps that agree on the atoms are equal (`lpOneAlg.continuousLinearMap_ext`, `lpOneAlg.continuousAlgHom_ext`). Three bridge theorems compare evaluations with the lift. `l1Weighted.aeval_of_norm_le_apply_real` is the Taylor one. `l1Chebyshev.evalLaurentC_circle_eq_eval` holds on symmetric sequences, $a_{-k} = a_k$, for $\nu \ge 1$. `Fourier.circleLift_apply_coe` is the circle one. For a positive submultiplicative weight on a commutative additive monoid and scalars in a complete normed field, the character correspondence is in [`RadiiPolynomial/Analysis/SequenceSpace/WeightedL1/Character.lean`](../RadiiPolynomial/Analysis/SequenceSpace/WeightedL1/Character.lean): every algebra homomorphism $\varphi$ into the scalars satisfies $\lVert\varphi(e_m)\rVert \le \omega_m$ (`lpOneAlg.norm_apply_single_le`), and `lpOneAlg.weightedCharEquiv` matches them with the families $\chi$ satisfying $\chi(0)=1$, $\chi(p+q)=\chi(p)\chi(q)$ and $\|\chi(p)\|\le\omega_p$, through `lpOneAlg.charEval`.

**Where $\ell^1$ meets the Duffing problem.** In the certificate, convolution by the center is the action of an element of $\ell^1$ on $\ell^2$: `WeightedLp.symbolAction₀`, $a \mapsto \sum_l a_l S_l$, where $S_l$ are the shifts. In the passage to functions, for $\nu > 1$ the coefficients are absolutely summable; `Fourier.realization_addRingConvolution` identifies the Fourier series of their convolution with the product of their Fourier series. Its proof applies `Fourier.realization_mul` in $\ell^1$ at weight $1$. The same Duffing equation is also certified on $\ell^2$ with weights $(1+|n|)^2$ and $(6/5)^{|n|}(1+|n|)^2$, by the same family theorem `Fourier.Duffing.duffing_existsUnique` and the same rational record. The cubic Duffing equation $u'' + u'/10 + 4u - u^3 = \cos t$ is certified on $\ell^2$ with the weight $(6/5)^{|n|}$ by the family of degree three. At the center, the derivative of the cubic power acts by convolution with $\beta = 3\,\bar a \star \bar a$. The preconditioned residual subtracts this action after the head and tail operators are applied. The cubic term is the smoothed triple convolution `WeightedLp.Bilateral.multiConvCMM`, bounded through the fibre sums $S_3(n)$; no product on $\ell^2$ is used. It is the case $p = 2$, index $\mathbb Z$, of `WeightedLp.multiConv`, the $d$-fold convolution with a multiplier on weighted $\ell^p$ over an additive commutative monoid for every $1 \le p \le \infty$, bounded when the fibre ratios $m_n / \prod_i m_{k_i}$ lie in $\ell^q$ with $q$ the conjugate exponent (`WeightedLp.norm_multiConv_apply_le`).

**A ring on a copy of the space.** If the ratio rows of the weight are bounded by $K$ at the conjugate exponent, `WeightedLp.convCLM` satisfies $\lVert x \star y\rVert \le K\lVert x\rVert\lVert y\rVert$, and the copy `WeightedLp.ConvolutionAlgebra` of the space with the norm $K\lVert\cdot\rVert$ is a normed commutative ring over a commutative index, with unit of norm $K m_0$; `WeightedLp.ConvolutionAlgebra.toRing` keeps the coordinates and scales norms and radii by $K$. The polynomial face `Fourier.PolynomialFace.existsUnique_rawF` evaluates a `CompPoly` nonlinearity in this ring and states its premises in the physical norm. On the polynomial carrier $m_n = (1+|n|)^2$, with $K = 10$, it certifies the zero of the polynomial-carrier Duffing problem once more (`FourierDuffing.Polynomial.Face.existsUnique_raw_polyFace`, with the statement of `FourierDuffing.Polynomial.Certificate.existsUnique_raw` and its axiom set); its curvature constant is the centred difference $2K\delta$ of the directional recursion of $X_0 \cdot X_0$.

**The product carrier and the affine transport.** On `l1Product 𝕜 u v`, `lpOneAlg.embFst` and `lpOneAlg.embSnd` embed the two factors as continuous algebra homomorphisms, and $\|c_n\|\le v_n$ gives the bounded linear map `lpOneAlg.evalSnd` with $e_{(m,n)}\mapsto c_n e_m$; the time slices `lpOneAlg.geomSlice` and `lpOneAlg.chebSlice` are the evaluations at $t^n$ and at $T_k(s)$, with $t$ projected onto $[-\rho, \rho]$ and $s$ onto $[-1, 1]$. For $\mu\ge1$ and $\|\beta\|(1+\mu)\le\rho$, write $\varphi$ for `CrossGeometry.affineSubst`. It sends the Taylor generator $e_1$ to $\beta(T_0+T_1)$ in the Chebyshev algebra. Write $J_T$ and $J_C$ for their integration operators, anchored at $0$ and $-1$, respectively. `CrossGeometry.affineSubstProd`, written $\Phi$, is the extension `lpOneAlg.mapSnd` of `CrossGeometry.affineSubst` to the second index. With $t_C = 2\beta t_T$ it satisfies $\tfrac{t_C}{2}(L \otimes J_C) \circ \Phi = \Phi \circ t_T(L \otimes J_T)$ for every bounded $L$ on the first factor (`CrossGeometry.smul_tensorOp_chebPrimitive_comp_affineSubstProd`), and for admissible real $b$ and $s \in [-1, 1]$ the Chebyshev slice at $s$ after it is the Taylor slice at $b(1 + s)$ (`CrossGeometry.chebSlice_comp_affineSubstProd`). The one-index identity $\beta\,(J_C \circ \varphi) = \varphi \circ J_T$ is proved by `AnchoredPrimitive.smul_comp_eq_of_map_apply_one_eq`, and `CrossGeometry.eq_affineSubst_of_intertwines` shows that every contractive algebra homomorphism $\varphi$ satisfying $J_C \circ \varphi = \lambda\,(\varphi \circ J_T)$ has $\lambda\ne0$ and equals `CrossGeometry.affineSubst` at $\beta = \lambda^{-1}$.

For the BBM example the Fourier multiplier is $d_k=-ik/(1+k^2)$ and $K$ combines this multiplier with time integration. The family theorem applies to $R(a)=a-b-K(a+\tfrac12a^2)$ on a real or complex Banach algebra with $K$ bounded and linear. Suppose $r>0$, $\|K\|\le\kappa$, and $\|R(\bar a)\|\le Y_0$. The inequality $Y_0+(\kappa(1+\|\bar a\|)-1)r+\kappa r^2<0$ gives exactly one zero of $R$ in the closed ball about $\bar a$ of radius $r$ (`BBM.existsUnique_zero_residual_id`). A contractive ring homomorphism $\Phi$ intertwining $K$ and $K'$ sends a zero in $\bar B_r(b)$ to a zero in $\bar B_r(\Phi b)$ (`BBM.map_mem_closedBall_residual_eq_zero`).

**Shared by the two initial value expansions.** `SystemBlockDiagData` lives on the $\mathbb N$-indexed `XL1`. Chebyshev reaches it through its one-sided storage, [`RadiiPolynomial/Analysis/SequenceSpace/Chebyshev/OneSided.lean`](../RadiiPolynomial/Analysis/SequenceSpace/Chebyshev/OneSided.lean). Further operator statements: `SystemBlockDiagData.Z₀_le_of_tailCancel`, `opNorm_le_max_block`, `opNorm_le_of_rowSum`, `WeightedLp.headBlock`, `WeightedLp.norm_convCLM_le` and `existsUnique_zero_transport`.

## F. One equation, two expansions

The two examples below solve $\dot u = u^2 - u$ with the same initial value $\tfrac12$ at different times. A change of basis alone keeps the time of the datum fixed.

| | Example 8.1 (Taylor) | Example 14.2.1 (Chebyshev) |
|---|---|---|
| Anchor | $u(0) = \tfrac12$ | $u(-1) = \tfrac12$ |
| Row 0 of $F$ | $a_0 - \tfrac12$: value at $0$ minus initial value | $\tfrac12 - a_0 - 2\sum_{n \ge 1} (-1)^n a_n$: initial value minus value at $-1$ |
| Space, $\nu$, $N$, $r_0$ | $\ell^1_{\nu^n}(\mathbb N)$, $1$, $10$, $1/10$ | $\ell^1_{\nu^{\lvert k\rvert}}(\mathbb Z)$, $2$, $40$, $10^{-6}$ (the radius of `main_theorem`; the computed radius `cert.r₀` is smaller) |
| Interval and class of the certified solution | open $(-1, 1) = (-\nu, \nu)$; `IVP.IsBallSolution` | closed $[-1, 1]$, whatever $\nu$; `ChebyshevIVP.IsSolution` |
| Trajectory radius | $\lVert\bar a\rVert + r_0$ | $1$ |
| Coefficient call | `IVP.TaylorCertQ.certify`, given checked data | `data.certifyK`, given its kernel-scale checks |
| Function call | `IVP.x_analytic_isBallSolution_of_rows` plus `IVP.IsBallSolution.eqOn` | `data.x_sol_isSolution_of_compPoly_of_rows_of_evalBound` plus `ChebyshevIVP.IsSolution.eqOn_of_compPoly` |
| Final theorem | `Example81.Cert.analytic_existsUnique` | `Example1421.Cert.analytic_solution_existsUnique_radius_one` |

### Keeping the datum at zero

Suppose a Taylor solution of a polynomial IVP lies within $r$ of a centre in
Taylor weight $s$. To read the same solution in one-sided cosine storage at
weight $\rho\ge 1$, check
$s\ge (\rho+\rho^{-1})/2$.
[The conversion theorem](../RadiiPolynomial/Analysis/SequenceSpace/Chebyshev/FromTaylor.lean)
constructs a linear map of norm at most one. The condition is necessary
even for a bounded linear conversion that may use the negative slots.
It concerns conversion of the whole space. Each polynomial separately has
a finite expansion at every weight.

[ChebyshevIVP.transfer_enclosure](../RadiiPolynomial/Applications/IVP/Chebyshev/FromTaylor.lean)
takes the weight inequality, the Taylor rows and the source ball membership.
The converted centre works with the same radius. The positive rows follow
from the realized derivative and the one-sided storage law. Every stored
competitor with the same rows and datum agrees by IVP uniqueness and
separation of coefficients. No inverse conversion is needed.

At $\rho=2$ the least source weight is $5/4$. The weight-one certificate
above therefore needs an additional estimate.
[Example81.Cosine.enclosure](../verification/comparator/IVP/TaylorCosine/README.md)
rechecks the same Taylor data at $5/4$ and transfers the $1/10$ enclosure
to a six-term cosine centre. No cosine inverse is computed.
The BBM example uses a different transformation, an affine substitution
(`BBMDilation.dilation_zero`, `BBMDilation.dilation_curve`).

### Comparing paths beyond the validation ball

For two continuous paths on a compact time interval with a common initial
term, first justify interval integrability of both integrands so the mild equations
can be subtracted. Supply a bound on the propagator and a
Lipschitz bound for the forcing difference along the paths to
[eqOn_of_volterra_sub](../RadiiPolynomial/Analysis/Calculus/Volterra.lean).
For a bounded bilinear action $B$, `eqOn_of_quadratic_volterra_sub` derives this
bound by splitting $B(u,u)-B(v,v)=B(u-v,u)+B(v,u-v)$.
Grönwall gives equality without a smallness test on the competitor.

In [ComplexHeat](../verification/comparator/Fourier/ComplexHeat/README.md)
the incoming value and interior Fourier equations recover the mild equation.
The theorem `heat_contour_solution` compares all trajectories continuous in
bilateral Fourier ℓ¹ with those data on the 256 active segments of a
single contour. The two contours give different profiles at their common
endpoint. See the [conclusion change](RENAMES.md#operator-responses-and-path-comparison)
for the components of each `Follows` proof.

## What else the library holds, and what the examples prove

The constructions come first, then the zero theorem each family uses, then the examples and their final statements.

**Coefficient lifts.** A family with $\|v_m\|\le C\omega_m$ in a Banach space defines the unique bounded linear map from weighted $\ell^1$ taking the atom $e_m$ to $v_m$ (`lpOneAlg.liftCLM`). If the target is a Banach algebra and the family satisfies the unit and product laws, the lift is an algebra homomorphism (`lpOneAlg.liftAlgHom`). With scalars in a complete normed field and a positive submultiplicative weight on a commutative additive monoid, `lpOneAlg.weightedCharEquiv` identifies scalar algebra homomorphisms with weight-bounded characters. Taylor and Fourier evaluation send $e_n$ to $t^n$ and $e_k$ to $e^{ik\theta}$, respectively, for $|t|\le\nu$ in the Taylor weight $\nu^n$ and on the unit circle for Fourier weight $\nu^{|k|}$ with $\nu\ge1$.

**Where the zero lives.** For Taylor in $L$ copies of $\ell^1_{\nu^n}(\mathbb N)$ (`XL1 ν L`), and for Chebyshev in $L$ copies of $\ell^1_{\nu^{|k|}}(\mathbb Z)$ (`XCheb ν L`). The Duffing certificates locate zeros in weighted $\ell^2$ with the weights $\nu^{|n|}$ (`X₂ ℂ ν`), $(1+|n|)^2$ and $(6/5)^{|n|}(1+|n|)^2$; the quadratic Fourier family behind them holds for every positive weight $m$ with $m(j+l) \le m(j)\,m(l)$. The cubic Duffing certificate locates its zero in $\ell^2$ with the weight $(6/5)^{|n|}$. The Fourier family of degree $d$ behind it holds for every such weight with finite fibre sums $S_d(n) = \sum_{k_1+\dots+k_d = n} \big(m_n / \prod_i m_{k_i}\big)^2$ and a bound on $\sqrt{S_d(n)}/|\mu_n|$ off the head. Each raw convolution coefficient $(a^{\star d})_n$ is then absolutely convergent. Applying the head matrix and the tail multiplier gives a bounded $d$-linear map into that space, and the space needs no product. Weighted $\ell^1$ acts on that space by convolution. On a weighted $\ell^p$ space, over a commutative index, whose weight has ratio rows $m_n/(m_a m_b)$ bounded by $K$ at the conjugate exponent, `Fourier.PolynomialFace.existsUnique_rawF` in [`RadiiPolynomial/Applications/Fourier/PolynomialFace.lean`](../RadiiPolynomial/Applications/Fourier/PolynomialFace.lean) gives exactly one zero of the raw map $\mu_n a_n - P(a)_n - g_n$ for one unknown and any polynomial nonlinearity $P$ written in `CompPoly`, with a finite head and a diagonal tail; its curvature premise is read off the syntax of $P$ in the physical norm. The polynomial-weight Duffing zero is certified this way as well (`FourierDuffing.Polynomial.Face.existsUnique_raw_polyFace`, with the statement of `FourierDuffing.Polynomial.Certificate.existsUnique_raw`). The exponential Fourier example, by contrast, finds its zero in complex $\ell^1$. The zero of Example 2.4.5 is a real number. The BBM coefficients have a Fourier index for space and a Taylor or Chebyshev index for time.

**Product carrier and affine transport.** On a [product index](../RadiiPolynomial/Analysis/SequenceSpace/WeightedL1/ProductCarrier.lean), the weight is $u_m v_n$. A weight-bounded family on the second index gives a bounded linear evaluation into the first factor (`lpOneAlg.evalSnd`). [Affine substitution](../RadiiPolynomial/Analysis/SequenceSpace/CrossGeometry/Affine.lean) changes Taylor time to Chebyshev time and intertwines their integration operators. The BBM example uses it to transport a coefficient zero.

**The BBM family.** For the periodic Benjamin–Bona–Mahony equation $u_t+u_x+uu_x-u_{xxt}=0$ with initial data $\cos x$, Fourier expansion in space and integration in time lead to $a=b+K(a+\tfrac12 a^2)$. The [BBM certificate](../RadiiPolynomial/Applications/BBM/) proves existence and uniqueness in a ball of Taylor coefficients. The Chebyshev result transports that zero. The formal conclusions concern coefficients and their time slices.

**Polynomial interpretation.** One syntax `CompPoly` gives both the vector field and the coefficient nonlinearity; evaluation commutes with it (`MvPolyBridge.eval_evalBanach`, in [`RadiiPolynomial/Algebra/`](../RadiiPolynomial/Algebra/)). The norm and Lipschitz constants read off the syntax also hold in an algebra whose unit has norm at most $u$ (`MvPolyBridge.CompPoly.normBoundU`, `MvPolyBridge.CompPoly.lipschitzBoundU`). On finitely supported coefficient data the syntax is evaluated exactly, with its value in the monoid algebra (`MvPolyBridge.CompPoly.evalFin`, `MvPolyBridge.CompPoly.toAddMonoidAlgebra_evalFin`); the rational leaf of the cubic Duffing certificate computes the powers of its candidate and the symbol of its derivative this way, over the Gaussian rationals.

**Operator estimates.** Finite-plus-tail block-diagonal operators on $(\ell^1_\nu)^L$ live in [`RadiiPolynomial/Operators/`](../RadiiPolynomial/Operators/) (`SystemBlockDiagData.norm_toCLM_le`: operator norm at most finite block norm plus tail bound). Operators on weighted $\ell^p$ live in [`RadiiPolynomial/Analysis/SequenceSpace/WeightedLp/Operators/`](../RadiiPolynomial/Analysis/SequenceSpace/WeightedLp/Operators/) (`WeightedLp.blockMap`, `WeightedLp.norm_diagCLM_le`). Multiplication operators are `lpOneAlg.mulLeftCLM` and `WeightedLp.convCLM`. The weighted $\ell^p$ space itself carries no ring structure; a copy of it with the norm $K\lVert\cdot\rVert$, `WeightedLp.ConvolutionAlgebra`, is a normed ring whose unit has norm $K m_0$, in general different from $1$.

**Rational-to-real soundness.** [`RadiiPolynomial/Certification/`](../RadiiPolynomial/Certification/) proves that rational checks imply the real bounds, for example the checked `IVP.TaylorCertQ` plan or `FinitePolynomial.Validation` for interval inputs.

Taylor and Chebyshev share the coefficient algebra, polynomial syntax and finite-plus-tail block estimates. The [guide](library-guide.md) identifies the family theorems and the operators each expansion uses.

**Which zero theorem each family uses.** The general and local forms are in the README and in `RadiiPolynomial/Core`.

For the IVPs the zero theorem uses the identity as its operator on the preconditioned map $G$. A separate injectivity argument recovers the original coefficient equations from $G(\tilde x) = 0$. The power-series family applies the theorem to its own map $x \mapsto P(x) - b$, with its real approximate inverse as operator, whose raw-zero detector is established by its checked finite head and nonzero tail symbol (`SeriesPolynomialTest.existsUnique`). The quadratic Fourier families on weighted $\ell^2$ and the BBM family (`BBM.existsUnique_zero_residual`) use the quadratic local forms in [`RadiiPolynomial/Core/Quadratic.lean`](../RadiiPolynomial/Core/Quadratic.lean). The Fourier family whose nonlinearity is one monomial $a^{\star d}$ of positive degree $d$ uses the monomial local form `monomial_radii_theorem_local` in [`RadiiPolynomial/Core/Monomial.lean`](../RadiiPolynomial/Core/Monomial.lean).

For several unknowns of different kinds the library also has a box theorem: on a finite product of Banach spaces with one radius per component, `RadiiPolynomial.box_fixedPoint_of_mapsTo` in [`RadiiPolynomial/Core/Box.lean`](../RadiiPolynomial/Core/Box.lean) gives exactly one fixed point in the box from its invariance and a matrix of bounds $K$ of the derivative blocks with $K\eta < \eta$ for a positive weight $\eta$. [`RadiiPolynomial/Core/BlockPolynomial.lean`](../RadiiPolynomial/Core/BlockPolynomial.lean) reads $K$ and the invariance off a polynomial map written as a sum of multilinear terms with one slot per argument (`box_zero_of_blockPoly`, `box_zero_of_blockPoly_remainder`); the terms need no algebra structure and no symmetry.

**The examples.** In Example 8.1 each number has one source.

| Where it comes from | Value | Source |
|---|---|---|
| Initial condition | `x₀` $= 1/2$ at $t = 0$, with the equation `f_cpoly`, the syntax of $x^2 - x$ | the example, [`Algebra.lean`](../RadiiPolynomial/Examples/IVP/Taylor/Example81/Algebra.lean) |
| Coefficient radius | `r_minus` $= 1/10$ | the example, [`Numbers.lean`](../RadiiPolynomial/Examples/IVP/Taylor/Example81/Numbers.lean) |
| Weight | `ν_val` $= 1$ | the example, [`Algebra.lean`](../RadiiPolynomial/Examples/IVP/Taylor/Example81/Algebra.lean) |
| Interval $(-1, 1)$ | the library's solution class `IVP.IsBallSolution` turns the weight into $(-\nu, \nu)$ | the library |
| Trajectory radius $R = \lVert\bar a\rVert + r_0$ | `R_traj`, a bound of $\lVert\tilde x\rVert$ on the coefficient ball; the family theorem accepts every such bound | the example, [`Analytic.lean`](../RadiiPolynomial/Examples/IVP/Taylor/Example81/Analytic.lean) |

Taylor and Chebyshev have function-level uniqueness theorems. The quadratic Duffing and the Riccati examples realize periodic solutions and prove uniqueness in coefficient balls; the cubic Duffing example proves uniqueness of a coefficient zero. The [guide](library-guide.md) gives the precise solution classes.

Further examples end in these statements.

| Example (under [`RadiiPolynomial/Examples/`](../RadiiPolynomial/Examples/)) | Final statement |
|---|---|
| [`PolynomialChaos/SquareRoot`](../RadiiPolynomial/Examples/PolynomialChaos/SquareRoot) | Using Breden's printed center and approximate inverse, `ChaosSquareRoot.Legendre.proposition_2_16` certifies the positive square root with real Legendre coefficient error at most $0.074$. The even Laurent presentation gives physical pointwise and mean bounds. The [reader package](../verification/comparator/PolynomialChaos/SquareRoot/README.md) identifies all three targets. |
| [`FiniteDimensional/Example245`](../RadiiPolynomial/Examples/FiniteDimensional/Example245) | `Example245.Cert.sqrt2`: exactly one $x$ with $x^2 = 2$ and $\lvert x - 13/10\rvert \le 3/20$ |
| [`FiniteDimensional/Lorenz84`](../RadiiPolynomial/Examples/FiniteDimensional/Lorenz84) | `RadiiPolynomial.Examples.FiniteDimensional.Lorenz84.lorenz84_branch`: one smooth curve of equilibria of the Lorenz-84 model over $[0.8, 0.925]$. At each parameter it is the only equilibrium within $0.007$, $0.0042$ or $0.0039$ (one radius for each of three segments) of the point of a polygon through four approximate equilibria. The [reader package](../verification/comparator/FiniteDimensional/Lorenz84/README.md) states the claim. |
| [`PowerSeries/Example77`](../RadiiPolynomial/Examples/PowerSeries/Example77) | Positive square-root branch (`Example77.Cert.x_analytic_sqrt`), with interior analyticity (`analyticOnNhd_x_analytic`) and $u(t)^2 = \lambda_0 + t$ for $\lvert t\rvert \le \nu$ |
| [`PowerSeries/LorenzRenormalization`](../RadiiPolynomial/Examples/PowerSeries/LorenzRenormalization) | `RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization.lorenz_renormalization_identities`: for the renormalization operator of Lorenz maps printed by Björn Winckler (arXiv:0908.0723v2, page 10, critical exponent 2), there are $\lambda \in (0, 1)$ and two power series with absolutely summable coefficients in the printed coordinates such that $\lambda = -f(f(-1))$, $\lambda f(x) = g(f(\lambda x))$ on $[-1, 0]$ and $\lambda g(x) = f(f(g(\lambda x)))$ on $[0, f(0)]$, with every evaluation inside its disk. The coefficients are within $1/10000$ in $\ell^1$ of twenty stated decimals. Hyperbolicity, uniqueness and the class of Lorenz maps of the paper are not treated. The [reader package](../verification/comparator/PowerSeries/LorenzRenormalization/README.md) states the claim. |
| [`IVP/Chebyshev/Blasius`](../RadiiPolynomial/Examples/IVP/Chebyshev/Blasius) | `RadiiPolynomial.Examples.IVP.Chebyshev.Blasius.blasius_approximation`: a solution of $F''' + FF'' = 0$, $F(0) = F'(0) = 0$, $F''(0) = 1$ exists on $[0, 5/2]$, and the polynomial printed by Costin and Tanveer (arXiv:1303.1416v1) approximates $F$, $F'$, $F''$ within $4\cdot10^{-6}$, $4.5\cdot10^{-6}$, $3.5\cdot10^{-6}$. `blasius_every_solution` gives the same bounds for every solution on this interval. The half line is not treated. The [reader package](../verification/comparator/IVP/Blasius/README.md) states both claims. |
| [`Fourier/Duffing`](../RadiiPolynomial/Examples/Fourier/Duffing) | `FourierDuffing.Certificate.duffing_analytic_solution`: a real-analytic $2\pi$-periodic solution of $u'' + u'/10 + 4u - u^2 = \cos t$, holomorphic on $\lvert\operatorname{Im} z\rvert < \log(6/5)$ |
| [`Fourier/Duffing/Cubic`](../RadiiPolynomial/Examples/Fourier/Duffing/Cubic) | `FourierDuffing.Cubic.Certificate.duffing_cubic_l2_existsUnique`: exactly one zero of the Fourier coefficient map of $u'' + u'/10 + 4u - u^3 = \cos t$ in the closed ball of radius $1/250000$ about the center in $\ell^2$ with weight $(6/5)^{\lvert n\rvert}$ |
| [`Fourier/Duffing/Combined`](../RadiiPolynomial/Examples/Fourier/Duffing/Combined) | `FourierDuffing.Combined.Enclosure.certified_closed_strip_error`: the combined-weight Duffing estimate bounds the reconstruction error on a whole closed complex strip |
| [`Fourier/Duffing/Polynomial/Eigenpair`](../RadiiPolynomial/Examples/Fourier/Duffing/Polynomial/Eigenpair) | `FourierDuffing.Polynomial.Eigenpair.duffing_eigenfunction_analytic`: an eigenvalue $\lambda > 4$ with a real-analytic periodic eigenfunction |
| [`Fourier/Duffing/Polynomial/Eigenpair`](../RadiiPolynomial/Examples/Fourier/Duffing/Polynomial/Eigenpair) | `FourierDuffing.Polynomial.Eigenpair.duffing_eigenpair_box` and `FourierDuffing.Polynomial.Eigenpair.duffing_eigenpair_box_remainder`: exactly one eigenpair $(v, \lambda)$ with $\langle v, v\rangle = 1$ in the box $\lVert v - \bar v\rVert \le 1/30$, $\lvert\lambda - \bar\lambda\rvert \le 13/100$, and in the box $\lVert v - \bar v\rVert \le 1/30$, $\lvert\lambda - \bar\lambda\rvert \le 1/5$; the one-radius inequality of the same bounds fails at every radius $r \ge 13/100$ |
| [`Fourier/Riccati`](../RadiiPolynomial/Examples/Fourier/Riccati) | `FourierRiccati.coefficient_error`: $\lvert a_n - \bar a_n\rvert \le \tfrac1{100}\,\nu^{-\lvert n\rvert}$ |
| [`Fourier/Exponential`](../RadiiPolynomial/Examples/Fourier/Exponential) | `FourierExponential.exponential_analytic_solution` gives the even periodic slab profile. `linearResponse_iff` and `truncation_contrast` describe the response of its symmetrized coefficient equation. |
| [`Fourier/EpitaxialGrowth`](../RadiiPolynomial/Examples/Fourier/EpitaxialGrowth) | `RadiiPolynomial.Examples.Fourier.EpitaxialGrowth.epitaxial_global_solution`: for the Fourier coefficients of $h_t = \Delta e^{-\Delta h}$ on the two-dimensional torus, every $\alpha \in (0, 1)$ and all data of mean zero with $\sum_k \lvert k\rvert^2 \lvert h_{0,k}\rvert \le (1-\alpha)/(2(2-\alpha))$ have a solution for all $t \ge 0$ with $\sum_k \lvert k\rvert^2 \sup_{t \ge 0} e^{\alpha t\lvert k\rvert} \lvert h_k(t)\rvert$ finite. This is the existence sentence of Theorem 1 of David M. Ambrose (arXiv:1807.01740v1, page 8) in dimension 2. Uniqueness, the radius of analyticity and other dimensions are not treated. The [reader package](../verification/comparator/Fourier/EpitaxialGrowth/README.md) states the claim. |
| [`Parameterization/KawaharaSoliton`](../RadiiPolynomial/Examples/Parameterization/KawaharaSoliton) | `RadiiPolynomial.Examples.Parameterization.KawaharaSoliton.kawahara_even_soliton`: the equation $u - \frac{1}{12}u'' + \frac{239}{2880}u'''' + \frac{15}{2}u^2 = 0$ on the line has an even nonzero solution $u$ of class $C^4$ that tends to 0 at both ends with $u'$, $u''$, $u'''$. Every element of the kernel of the linearization at $u$ that is of class $C^4$ and tends to 0 at both ends with its derivatives through order 3 is a real multiple of $u'$. The linearization has a real eigenvalue within $1/1000$ of $-1.145218$ with an even nonzero eigenfunction that tends to 0. This is the travelling-wave form of the Kawahara equation at $T = 0.35$, $c = 0.9$ of Matthieu Cadiot, Jean-Philippe Lessard and Jean-Christophe Nave (arXiv:2302.12877v3, pages 31, 35 and 37). The distance to an approximation, uniqueness, simplicity of that eigenvalue and stability in time are not treated. The [reader package](../verification/comparator/Parameterization/KawaharaSoliton/README.md) states the claim. |
| [`Galerkin/Fisher`](../RadiiPolynomial/Examples/Galerkin/Fisher.lean) | `ExampleFisher.norm_A_fderiv_fisherGalerkin_sub_le`: a $Z_2$ bound alone |
| [`BBM/TaylorSource`](../RadiiPolynomial/Examples/BBM/TaylorSource.lean) | `BBMDilation.existsUnique_zero_T` certifies exactly one Fourier–Taylor coefficient zero in the closed ball of radius $1/4$ about the initial cosine coefficients, for final time $1/5$. |
| [`BBM/Dilation`](../RadiiPolynomial/Examples/BBM/Dilation.lean) | For $\mu\ge1$, $\beta>0$ and $\beta(1+\mu)\le1$, `BBMDilation.dilation_zero` transports that zero to reflection-symmetric Chebyshev coefficients for final time $2\beta/5$. |

Tighter residual estimates locate the same zero inside the larger uniqueness ball. BBM computes the residual norm (radius $1/5$ inside $1/4$), Riccati computes its square ($1/70000$ inside $1/100$), and the Duffing eigenpair bounds the effect of uncertainty in the potential by Schur's test ($1/350$ inside $1/20$).

The same logistic equation is also solved by a Chebyshev series anchored at $u(-1) = \tfrac12$ on $[-1, 1]$ (`Example1421.Cert.analytic_solution_existsUnique_radius_one`). The [library guide](library-guide.md) compares the two expansions row by row.

The examples verify finite numerical conditions, and soundness theorems convert them into analytic bounds. `decide +kernel` evaluates a decision in the kernel. `native_decide` uses compiled evaluation; `#print axioms` shows which native checks a particular theorem depends on. Each such check enters the proof as its own axiom, so accepting it means trusting the compiler for that check. Example 8.1 checks $Y_0$ by `native_decide`; Example 14.2.1 uses kernel evaluation for its finite certificate checks.

## Verification and navigation

`decide +kernel` checks a finite proposition in the kernel. `native_decide` uses compiled evaluation and contributes a named axiom; inspect a final declaration with `#print axioms` to see its dependencies. Rebuilding a wrapper is not the same as executing a comparator challenge or recomputing all numerical leaves.

From the package root, `lake build` checks the library, essential examples and certification comparisons through `RadiiPolynomialExamples`. Plain `import RadiiPolynomial` contains the public library; import `RadiiPolynomial.Examples` for the essential examples. The five data-backed literature examples are opt-in: `lake build RadiiPolynomial.Examples.Literature`. The independent archived-matrix proof and the manual Example 7.7 estimates build together with `lake build RadiiPolynomial.Examples.SupplementaryChecks`. Follow the [architecture](../ARCHITECTURE.md) for dependency rules, and the [new-problem guide](new-problem.md) for the current API rather than historical rename records.
