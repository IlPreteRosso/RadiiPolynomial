# RadiiPolynomial library guide

The [README](../README.md) works through Example 8.1. This guide traces its proof to the source and compares the coefficient spaces, family theorems and numerical checks used by the other examples.

## A. The proof path of Example 8.1

Each arrow of the flowchart in the [README](../README.md) is a theorem on the proof path of `Example81.Cert.analytic_existsUnique`. The example calls some of them; the others run inside the family theorem it calls.

| Arrow | Theorem |
|---|---|
| 1 | `IVP.StdIVPDataQ.Y₀_sound`, `IVP.StdIVPDataQ.defectZBy_sound`, `IVP.StdIVPDataQ.Z₁ker_sound`, `IVP.StdIVPDataQ.Z₂_sound` |
| 2 | `IVP.StdIVPData.existsUnique`, which calls `general_radii_polynomial_theorem` |
| 3 | `IVP.StdIVPData.ivpCoeffs_zero_of_G_zero` |
| 4 | `IVP.solves_ODE_of_F_zero` |
| 5 | `IVP.analytic_solution_unique` |

Arrow 1. The four soundness theorems turn rational clauses into the real bounds: `IVP.StdIVPDataQ.ChecksY₀`, `IVP.StdIVPDataQ.ChecksZ₀By`, `IVP.StdIVPDataQ.ChecksDF` together with `IVP.StdIVPDataQ.ChecksZ₁ker`, and `IVP.StdIVPDataQ.ChecksZ₂`. The $Y_0$ clause is closed by `native_decide` and the others by `decide +kernel`; the radii inequality is closed by `norm_num`.

Arrow 2. `IVP.StdIVPData.existsUnique_of_compPoly` calls `IVP.StdIVPData.existsUnique`. That theorem calls `general_radii_polynomial_theorem` on $G$, with the identity as the theorem's operator; the injectivity it needs is that of the identity.

Arrow 3. `IVP.StdIVPData.defect_finBlockNorm_lt_one_of_radii` derives from $p(r_0) < 0$ that the finite block of the defect has norm below $1$. The finite block of the example's approximate inverse $A$ is then injective, and its tail diagonal $1/n$ is nonzero. With these, `IVP.StdIVPData.ivpCoeffs_zero_of_G_zero` recovers the raw coefficient equations $F(\tilde x) = 0$ from $G(\tilde x) = 0$; no bounded inverse is constructed. The example states the outcome of arrows 2 and 3 together as `Example81.Cert.ivp_main_theorem`: exactly one $\tilde x$ in the ball satisfies $F(\tilde x) = 0$.

Arrow 4. `IVP.solves_ODE_of_F_zero` differentiates $t \mapsto \sum_n \tilde x_n t^n$ termwise on $|t| < \nu$. It uses `MvPolyBridge.eval_evalBanach`: evaluation commutes with the polynomial.

Arrow 5. `IVP.analytic_solution_unique` reads a Lipschitz constant of the field on the trajectory ball off the polynomial syntax. It then calls Mathlib's `ODE_solution_unique_of_mem_Ioo`.

## B. The radii-polynomial theorem in full, its variants, and which family calls which

Let $E$ be a real Banach space, $V$ a real normed space, $f : E \to V$ differentiable, $\bar x \in E$ and $r_0 > 0$. Let $A : V \to E$ be bounded, linear and injective, and $A^\dagger : E \to V$ bounded and linear. If

$$
\text{(Y)}\ \|A f(\bar x)\| \le Y_0,\qquad \text{(Z0)}\ \|I - AA^\dagger\| \le Z_0,\qquad \text{(Z1)}\ \|A(A^\dagger - Df(\bar x))\| \le Z_1,
$$

$$
\text{(Z2)}\ \|A(Df(c) - Df(\bar x))\| \le Z_2(r_0)\,r_0 \text{ for every } c \in \bar B_{r_0}(\bar x),\qquad \text{(P)}\ p(r_0) = Z_2(r_0)\,r_0^2 - (1 - Z_0 - Z_1)\,r_0 + Y_0 < 0,
$$

then exactly one $\tilde x \in \bar B_{r_0}(\bar x)$ satisfies $f(\tilde x) = 0$ (`RadiiPolynomial.general_radii_polynomial_theorem`). $Z_2$ may depend on $r_0$; in Example 8.1 it is a constant.

[`RadiiPolynomial/Core/Theorem.lean`](../RadiiPolynomial/Core/Theorem.lean) also holds the local forms, which need derivative data on the ball only. `general_radii_polynomial_theorem_local` is one, and the global theorem is its corollary. `general_radii_polynomial_theorem_nondegenerate_local` also places the zero in the open ball and makes $Df(\tilde x)$ invertible. The file also holds the finite-dimensional form `enclosure_of_radii`, which has no injectivity hypothesis. [`RadiiPolynomial/Core/Quadratic.lean`](../RadiiPolynomial/Core/Quadratic.lean) has `quadratic_radii_theorem_local` and `quadratic_radii_theorem_nondegenerate_local` for $f(x) = c + Lx + B(x, x)$. The first is a corollary of the second, which applies `general_radii_polynomial_theorem_nondegenerate_local`. [`RadiiPolynomial/Core/Monomial.lean`](../RadiiPolynomial/Core/Monomial.lean) has `monomial_radii_theorem_local` and `monomial_radii_theorem_nondegenerate_local` for $f(x) = c + Lx + B(x, \dots, x)$ with $B$ continuous and $d$-linear, not assumed symmetric, and the curvature $Z_2(r) = d\,K\,H_{d-1}(\rho + r, \rho)$, where $\lVert A B\rVert \le K$, $\lVert\bar x\rVert \le \rho$, $H_0 = 0$ and $H_{j+1}(a, b) = a^j + b\,H_j(a, b)$ (`powDivDiff`). Again the first is a corollary of the second, which applies `general_radii_polynomial_theorem_nondegenerate_local`.

For the IVPs the zero theorem uses the identity as its operator on the preconditioned map $G$. A separate injectivity argument recovers the original coefficient equations from $G(\tilde x) = 0$ (arrow 3). The power-series zeros call the global theorem on the map $x \mapsto P(x) - b$ itself, with the real approximate inverse as operator and its injectivity proved from the $Z_0$ check (`PolyZeroData.existsUnique`). The quadratic Fourier families on weighted $\ell^2$ call `quadratic_radii_theorem_local`, and the Fourier family of degree $d$ calls `monomial_radii_theorem_local`; the eigenpair calls `quadratic_radii_theorem_nondegenerate_local`. The BBM family calls `quadratic_radii_theorem_local` through `BBM.existsUnique_zero_residual`, and its example uses the identity as approximate inverse (`BBM.existsUnique_zero_residual_id`). The exponential Fourier example calls `general_radii_polynomial_theorem_nondegenerate_local` directly. The scalar example goes through `enclosure_of_radii`. The Galerkin example [`Galerkin/Diblock`](../RadiiPolynomial/Examples/Galerkin/Diblock.lean) goes through `rp_transport_local` in [`RadiiPolynomial/Core/Transport.lean`](../RadiiPolynomial/Core/Transport.lean). Some examples end in a bound rather than a zero, such as the $Z_2$ bound `ExampleFisher.norm_A_fderiv_fisherGalerkin_sub_le`.

## C. The two numerical records of the Taylor family

`IVP.StdIVPData` holds the rational columns of the finite blocks of the approximate inverse $A$ and approximate derivative $A^\dagger$, and the coefficients of $\bar a$. It also holds the weight as a rational, with a proof that its cast equals the real $\nu$. From these the library builds $A$ (tail $1/n$), the approximate derivative $A^\dagger$ (tail $n$), the defect $I - AA^\dagger$, $B = AA^\dagger$, $\bar a$ and $G$. `IVP.StdIVPDataQ` holds the same rational fields without the real weight, and each of its check clauses is a decidable proposition about it.

## D. Family theorems of each expansion

| Family | Function-level statement | Coefficient zero only |
|---|---|---|
| Taylor initial value problem | `IVP.StdIVPData.analytic_existsUnique_of_compPoly_of_radii` | `IVP.StdIVPData.existsUnique_of_compPoly` |
| Chebyshev initial value problem | `ChebyshevIVP.StdChebIVPData.solution_existsUnique_of_compPoly` | `ChebyshevIVP.StdChebIVPData.existsUnique_of_compPoly` |
| Quadratic Fourier family | no single statement: for $\nu > 1$, `Fourier.realRealization_secondOrder` realizes a conjugate-symmetric coefficient solution for a second-order quadratic symbol | `Fourier.Quadratic.existsUnique_rawF`; for Duffing, the conjugate-symmetric zero in one statement, `Fourier.Duffing.duffing_existsUnique_real` |
| Fourier family of degree $d$ | none | `Fourier.Monomial.existsUnique_rawF`; for the Duffing equation of degree $d$, `Fourier.DuffingMonomial.duffing_existsUnique` |
| BBM family | none | `BBM.existsUnique_zero_residual`, and with the identity as approximate inverse `BBM.existsUnique_zero_residual_id`; `BBM.map_mem_closedBall_residual_eq_zero` carries a zero along a contractive ring homomorphism that intertwines the operators |

| | Taylor | Chebyshev | Fourier (Duffing) | Scalar (Example 2.4.5) | BBM (Taylor time) |
|---|---|---|---|---|---|
| The zero lives in | `XL1 ν L`, $L$ copies of `l1Weighted ν` $=$ `lpOneAlg ℕ (ScaledReal ν)` | `XCheb ν L`, $L$ copies of `l1Chebyshev ν` $=$ `lpOneAlg ℤ (ScaledRealZ ν)` | `WeightedLp ℤ (WeightedScalar ℂ m) 2`, weighted $\ell^2$ for a positive weight $m$ with $m(j+l) \le m(j)\,m(l)$; at $m_n = \nu^{\lvert n\rvert}$ it is `X₂ ℂ ν` $=$ `WeightedLp ℤ (geomFiberZ ℂ ν) 2` | $\mathbb R$ | `l1Product ℂ u v`, weighted $\ell^1$ on $\mathbb Z \times \mathbb N$ with weight $u_k\,\rho^n$ |
| Function of the coefficients | $\sum_n a_n t^n$ (`l1Weighted.eval`) | $a_0 + 2\sum_{k \ge 1} a_k T_k(t)$ (`l1Chebyshev.eval`) | $\sum_n a_n e^{int}$ (`Fourier.realization`) | none | none; the time slice `lpOneAlg.geomSlice` at $t$ is a Fourier sequence |
| Family theorem | `IVP.StdIVPData.analytic_existsUnique_of_compPoly_of_radii` | `ChebyshevIVP.StdChebIVPData.solution_existsUnique_of_compPoly` | `Fourier.Duffing.duffing_existsUnique`, through `Fourier.Quadratic.existsUnique_rawF`; for the cubic equation `Fourier.DuffingMonomial.duffing_existsUnique`, through `Fourier.Monomial.existsUnique_rawF` | `StdFinDimData.existsUniqueC` | `BBM.existsUnique_zero_residual_id` |
| Rational checker | `IVP.StdIVPDataQ` | `ChebyshevIVP.ChebCertQ` with `ChebyshevIVP.StdChebIVPData.certified_of_checksK` | `QuadFourierLeafQ`, whose rational weight `wQ` is a function of the index, with `QuadFourierLeafQ.cert_spec`; for the cubic equation `MonoFourierLeafQ` with `MonoFourierLeafQ.cert_spec`; both extend the head record `HeadFourierLeafQ` | `StdFinDimData.ChecksC` | none: the example computes the norm of the residual at the center, `BBMDilation.norm_residual_bT` |
| Uniqueness holds among | functions on $(-\nu, \nu)$ with trajectory in the ball, derivative at every point (`IVP.IsBallSolution`) | functions continuous on $[-1, 1]$, right derivative on $[-1, 1)$, trajectory in the ball (`ChebyshevIVP.IsSolution`; uniqueness by `ChebyshevIVP.solution_unique`) | coefficient zeros in the $\ell^2$ ball | reals in the interval | coefficient zeros in the ball |

## E. The coefficient spaces in more detail

The universal properties are in [`RadiiPolynomial/Analysis/SequenceSpace/WeightedL1/UniversalProperty.lean`](../RadiiPolynomial/Analysis/SequenceSpace/WeightedL1/UniversalProperty.lean). The lift `lpOneAlg.liftCLM` has norm at most $C$ (`lpOneAlg.norm_liftCLM_le`). Maps that agree on the atoms are equal (`lpOneAlg.continuousLinearMap_ext`, `lpOneAlg.continuousAlgHom_ext`). Three bridge theorems compare evaluations with the lift. `l1Weighted.aeval_of_norm_le_apply_real` is the Taylor one. `l1Chebyshev.evalLaurentC_circle_eq_eval` holds on symmetric sequences, $a_{-k} = a_k$, for $\nu \ge 1$. `Fourier.circleLift_apply_coe` is the circle one. For a positive submultiplicative weight on a commutative additive monoid and scalars in a complete normed field, the character correspondence is in [`RadiiPolynomial/Analysis/SequenceSpace/WeightedL1/Character.lean`](../RadiiPolynomial/Analysis/SequenceSpace/WeightedL1/Character.lean): every algebra homomorphism $\varphi$ into the scalars satisfies $\lVert\varphi(e_m)\rVert \le \omega_m$ (`lpOneAlg.norm_apply_single_le`), and `lpOneAlg.weightedCharEquiv` matches them with the families $\chi$ satisfying $\chi(0)=1$, $\chi(p+q)=\chi(p)\chi(q)$ and $\|\chi(p)\|\le\omega_p$, through `lpOneAlg.charEval`.

**Where $\ell^1$ meets the Duffing problem.** In the certificate, convolution by the center is the action of an element of $\ell^1$ on $\ell^2$: `WeightedLp.symbolAction₀`, $a \mapsto \sum_l a_l S_l$, where $S_l$ are the shifts. In the passage to functions, for $\nu > 1$ the coefficients are absolutely summable; `Fourier.realization_addRingConvolution` identifies the Fourier series of their convolution with the product of their Fourier series. Its proof applies `Fourier.realization_mul` in $\ell^1$ at weight $1$. The same Duffing equation is also certified on $\ell^2$ with weights $(1+|n|)^2$ and $(6/5)^{|n|}(1+|n|)^2$, by the same family theorem `Fourier.Duffing.duffing_existsUnique` and the same rational record. The cubic Duffing equation $u'' + u'/10 + 4u - u^3 = \cos t$ is certified on $\ell^2$ with the weight $(6/5)^{|n|}$ by the family of degree three. At the center, the derivative of the cubic power acts by convolution with $\beta = 3\,\bar a \star \bar a$. The preconditioned residual subtracts this action after the head and tail operators are applied. The cubic term is the smoothed triple convolution `WeightedLp.Bilateral.multiConvCMM`, bounded through the fibre sums $S_3(n)$; no product on $\ell^2$ is used.

**The product carrier and the affine transport.** On `l1Product 𝕜 u v`, `lpOneAlg.embFst` and `lpOneAlg.embSnd` embed the two factors as continuous algebra homomorphisms, and $\|c_n\|\le v_n$ gives the bounded linear map `lpOneAlg.evalSnd` with $e_{(m,n)}\mapsto c_n e_m$; the time slices `lpOneAlg.geomSlice` and `lpOneAlg.chebSlice` are the evaluations at $t^n$ and at $T_k(s)$, with $t$ projected onto $[-\rho, \rho]$ and $s$ onto $[-1, 1]$. For $\mu\ge1$ and $\|\beta\|(1+\mu)\le\rho$, write $\varphi$ for `CrossGeometry.affineSubst`. It sends the Taylor generator $e_1$ to $\beta(T_0+T_1)$ in the Chebyshev algebra. Write $J_T$ and $J_C$ for their integration operators, anchored at $0$ and $-1$, respectively. `CrossGeometry.affineSubstProd`, written $\Phi$, is the extension `lpOneAlg.mapSnd` of `CrossGeometry.affineSubst` to the second index. With $t_C = 2\beta t_T$ it satisfies $\tfrac{t_C}{2}(L \otimes J_C) \circ \Phi = \Phi \circ t_T(L \otimes J_T)$ for every bounded $L$ on the first factor (`CrossGeometry.smul_tensorOp_chebPrimitive_comp_affineSubstProd`), and for admissible real $b$ and $s \in [-1, 1]$ the Chebyshev slice at $s$ after it is the Taylor slice at $b(1 + s)$ (`CrossGeometry.chebSlice_comp_affineSubstProd`). The one-index identity $\beta\,(J_C \circ \varphi) = \varphi \circ J_T$ is proved by `AnchoredPrimitive.smul_comp_eq_of_map_apply_one_eq`, and `CrossGeometry.eq_affineSubst_of_intertwines` shows that every contractive algebra homomorphism $\varphi$ satisfying $J_C \circ \varphi = \lambda\,(\varphi \circ J_T)$ has $\lambda\ne0$ and equals `CrossGeometry.affineSubst` at $\beta = \lambda^{-1}$.

For the BBM example the Fourier multiplier is $d_k=-ik/(1+k^2)$ and $K$ combines this multiplier with time integration. The family theorem applies to $R(a)=a-b-K(a+\tfrac12a^2)$ on a real or complex Banach algebra with $K$ bounded and linear. Suppose $r>0$, $\|K\|\le\kappa$, and $\|R(\bar a)\|\le Y_0$. The inequality $Y_0+(\kappa(1+\|\bar a\|)-1)r+\kappa r^2<0$ gives exactly one zero of $R$ in the closed ball about $\bar a$ of radius $r$ (`BBM.existsUnique_zero_residual_id`). A contractive ring homomorphism $\Phi$ intertwining $K$ and $K'$ sends a zero in $\bar B_r(b)$ to a zero in $\bar B_r(\Phi b)$ (`BBM.map_mem_closedBall_residual_eq_zero`).

**Shared by the two initial value expansions.** `SystemBlockDiagData` lives on the $\mathbb N$-indexed `XL1`. Chebyshev reaches it through its one-sided storage, [`RadiiPolynomial/Analysis/SequenceSpace/Chebyshev/OneSided.lean`](../RadiiPolynomial/Analysis/SequenceSpace/Chebyshev/OneSided.lean). Further operator statements: `SystemBlockDiagData.Z₀_le_of_tailCancel`, `opNorm_le_max_block`, `opNorm_le_of_rowSum`, `WeightedLp.headBlock`, `WeightedLp.norm_convCLM_le` and `existsUnique_zero_transport`.

## F. One equation, two expansions

The library proves $\dot u = u^2 - u$ with value $\tfrac12$ twice. These are different initial value problems: the anchors differ, and neither theorem is transported into the other. The affine substitution transports a Taylor zero into Chebyshev zeros in the BBM example only (`BBMDilation.dilation_zero`, `BBMDilation.dilation_curve`).

| | Example 8.1 (Taylor) | Example 14.2.1 (Chebyshev) |
|---|---|---|
| Anchor | $u(0) = \tfrac12$ | $u(-1) = \tfrac12$ |
| Row 0 of $F$ | $a_0 - \tfrac12$: value at $0$ minus initial value | $\tfrac12 - a_0 - 2\sum_{n \ge 1} (-1)^n a_n$: initial value minus value at $-1$ |
| Space, $\nu$, $N$, $r_0$ | $\ell^1_{\nu^n}(\mathbb N)$, $1$, $10$, $1/10$ | $\ell^1_{\nu^{\lvert k\rvert}}(\mathbb Z)$, $2$, $40$, $10^{-6}$ |
| Interval and solution class | open $(-1, 1) = (-\nu, \nu)$; `IVP.IsBallSolution` | closed $[-1, 1]$, whatever $\nu$; `ChebyshevIVP.IsSolution` |
| Trajectory radius | $\lVert\bar a\rVert + r_0$ | $1$ |
| Coefficient call | `existsUnique_of_compPoly`, given the real bounds | `certified_of_checksK`, given one conjunction of kernel checks |
| Function call | `analytic_existsUnique_of_compPoly_of_radii` | `analytic_solution_existsUnique_of_two_le_of_compPoly`, which uses $\nu \ge 2$ |
| Final theorem | `Example81.Cert.analytic_existsUnique` | `Example1421.Cert.analytic_solution_existsUnique_radius_one` |

## G. An inventory of the source

These are counts of source files and of source occurrences, not an account of trust.

| Directory (tracked files) | What lives there |
|---|---|
| [`RadiiPolynomial/Algebra/`](../RadiiPolynomial/Algebra/) (20) | convolution; the polynomial syntax `CompPoly` and its meaning |
| [`RadiiPolynomial/Analysis/`](../RadiiPolynomial/Analysis/) (88) | `lpOneAlg`, `WeightedLp`, the evaluations, multiplication operators, the $d$-fold convolution on weighted $\ell^2$, operators on weighted $\ell^p$, the product carrier, the affine substitution |
| [`RadiiPolynomial/Core/`](../RadiiPolynomial/Core/) (6, and the facade [`RadiiPolynomial/Core.lean`](../RadiiPolynomial/Core.lean)) | the radii-polynomial theorem and its local, finite-dimensional, quadratic and monomial forms |
| [`RadiiPolynomial/Operators/`](../RadiiPolynomial/Operators/) (12) | finite weighted matrices; finite-plus-tail block-diagonal operators on $(\ell^1_\nu)^L$ |
| [`RadiiPolynomial/Applications/`](../RadiiPolynomial/Applications/) (37) | equation families: initial value problems, power-series zeros, finite-dimensional, Galerkin, Fourier, BBM |
| [`RadiiPolynomial/Certification/`](../RadiiPolynomial/Certification/) (20, and the facade [`RadiiPolynomial/Certification.lean`](../RadiiPolynomial/Certification.lean)) | rational versions of the bounds and their soundness; the LeanCert adapter |
| [`RadiiPolynomial/Examples/`](../RadiiPolynomial/Examples/) (54, and 11 tests, and the facade [`RadiiPolynomial/Examples.lean`](../RadiiPolynomial/Examples.lean)) | end consumers |

Each directory imports only directories above it in the table, except that Algebra and Analysis import each other. Comments removed, the source contains 54 occurrences of `decide +kernel`, 54 of `native_decide` and 3 of `finsum_bound` under [`RadiiPolynomial/Examples/`](../RadiiPolynomial/Examples/) outside the tests, 7 of `decide +kernel` in the tests, and none of the three in the other directories. LeanCert, the package that provides `finsum_bound`, is imported only by [`RadiiPolynomial/Certification/LeanCertAdapter.lean`](../RadiiPolynomial/Certification/LeanCertAdapter.lean).

## H. The checks in detail

With `decide +kernel` the Lean kernel itself evaluates the check. With `native_decide` the check runs as compiled code, and each call adds one auxiliary axiom to the example's own module, asserting that this particular check evaluated to true. A final theorem's axiom set is that of its whole proof. Example 8.1 checks $Y_0$ by `native_decide`, $Z_0$, $Z_1$ and $Z_2$ by `decide +kernel`, and the radii inequality by `norm_num`. LeanCert's `finsum_bound` is called by Example 8.3 only. The Duffing numbers module assembles seventeen native chunk checks into the clause `QuadFourierLeafQ.ChunkChecks` of its rational record `leaf`. The polynomial and combined carriers are leaves of the same record, `FourierDuffing.Polynomial.Numbers.polyLeaf` and `FourierDuffing.Combined.Numbers.combLeaf` (the leaf `leaf` with the weight, the constants and the chunk bounds replaced), and each decides its `QuadFourierLeafQ.ChunkChecks` by one `native_decide`. The cubic Duffing numbers module decides the clause `MonoFourierLeafQ.ChunkChecks` of its leaf by one `native_decide`, and its leaf obligations and its radii inequality by one `decide +kernel` each. The Duffing eigenpair checks the constants of its sharper $Y_0$ bound, the rows and columns of its Schur bound included, in one further `decide +kernel` call, `FourierDuffing.Polynomial.Eigenpair.checks_Y0_sharp`. BBM computes $\|R(\bar a)\|=671/5000$ (`BBMDilation.norm_residual_bT`). Riccati computes $\|G(\bar a)\|^2$ exactly (`FourierRiccati.norm_sq_defect`) and uses the rational bound $Y_0=11/10^6$. The resulting location theorems are `BBMDilation.xT_mem_one_fifth`, `FourierRiccati.coefficient_ball_small` and, for the normalized Duffing eigenpair, `FourierDuffing.Polynomial.Eigenpair.duffing_eigenpair_mem_small`.

## I. Where to go next

1. [`RadiiPolynomial/Core/Theorem.lean`](../RadiiPolynomial/Core/Theorem.lean): the radii-polynomial theorem and its variants.
2. [`RadiiPolynomial/Examples/IVP/Taylor/Example81/Certificate.lean`](../RadiiPolynomial/Examples/IVP/Taylor/Example81/Certificate.lean): the worked example's checks and coefficient zero; [`Analytic.lean`](../RadiiPolynomial/Examples/IVP/Taylor/Example81/Analytic.lean) beside it has the solution.
3. [`RadiiPolynomial/Applications/IVP/Taylor/Analytic.lean`](../RadiiPolynomial/Applications/IVP/Taylor/Analytic.lean): the Taylor family theorems and the solution class.
4. [`RadiiPolynomial/Analysis/SequenceSpace/WeightedL1/UniversalProperty.lean`](../RadiiPolynomial/Analysis/SequenceSpace/WeightedL1/UniversalProperty.lean): the universal properties of the coefficient algebra.
5. [`RadiiPolynomial/Examples/Fourier/Duffing/Analytic.lean`](../RadiiPolynomial/Examples/Fourier/Duffing/Analytic.lean): the Fourier result.
6. [`ARCHITECTURE.md`](../ARCHITECTURE.md): the maintainer's reference, with the import rules.
