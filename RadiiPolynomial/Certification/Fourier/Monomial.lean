import RadiiPolynomial.Certification.Fourier.Head
import RadiiPolynomial.Applications.Fourier.Monomial

/-!
# Rational-leaf adapter for the Fourier family of degree `d` on `ℓ²`

A certificate of the Fourier family of degree `d = e + 1` (`Applications/Fourier/Monomial.lean`)
at a finite head `headF N = Icc (−N) N`, a positive weight `m : ℤ → ℝ` with
`hm : Moderate m m 1` and a symbol `μ` is, on the numerical side, an exact rational leaf: the
head record `HeadFourierLeafQ` of `Certification/Fourier/Head.lean` (the rational weight `wQ`,
the symbol mirror `muQ`, the candidate `ā` and the head matrix `M` as integer pairs over a common
denominator, the `Z₀` and `Z₁` constants and the row and column chunks; its band `B` is the band
of the symbol `β = d · ā^{⋆e}`), extended by the exponent `e`, the band `A` of the candidate, the
forcing mirror `forcQ`, rational upper bounds `sQ n` of the fibre sums
`S_d(n) = ∑' k, fibreRatioSq m d n k` at the head indices, the `Y₀` constant, the squared tail
constant `T2c`, the constant `Kc` of the nonlinearity, the centre radius `rhoC` and the chunks of
the `Y₀` residual and of the head double sum. This module is the adapter from such a leaf to the
family's head certificate `Cert (headF N) μ hm e` on the carrier
`X = WeightedLp ℤ (WeightedScalar ℂ m) 2`, generic in the weight, the symbol, the forcing, `N`,
`B`, `A` and `e` (no equation-specific data):

* **the exact evaluation**: the candidate as exact finite data over the Gaussian rationals on the
  band list `idx A` (`abarFin`), the power `ā^{⋆j}` as the exact finite evaluation of `X^j`
  (`powFin`, `CompPoly.evalFin`) and the symbol `β = (e + 1) · ā^{⋆e}` as that of `(e + 1) X^e`
  (`symFin`); the leaf computes the powers and the symbol by `evalFin` only, and reads the
  maps of the head record at the symbol mirror `pairCoeff symFin`, and the residual
  `μ ā − ā^{⋆(e+1)} − g` (`residQ`), the coefficients `GQ` of the preconditioned residual and the
  `Y₀` summand `y0Term` over the residual list `idx (max N ((e + 1) A))` at the computed power
  `powFin (e + 1)`; the rows `urowSqQ` of the head double sum `∑_{i,n} |M_in|² w_i² sQ_n / w_n²`
  (EXACT squared moduli);
* **the leaf** `MonoFourierLeafQ` and its two decidable obligations: `Checks` (the obligations
  `ChecksZ (pairCoeff symFin)` of the head record, the band of the candidate, `e A ≤ B`, the
  chunk coverage of the residual and head lists, the `Y₀` combination, `U² + T2c ≤ Kc²` with `U²`
  the sum of the head parts, the centre norm `‖ā‖² ≤ rhoC²`, nonnegativity; one
  `decide +kernel`) and `ChunkChecks` (the obligations `ChunkChecksZ (pairCoeff symFin)` and the
  per-chunk `Y₀` and head bounds, one `native_decide` at the consumer);
* **the bridges** under `hw : m n = wQ n` (every `n`), `hμ : μ n = toC (muQ n)`,
  `hg : coeff g n = toC (forcQ n)` and `hsQ : S_d(n) ≤ sQ n` on the head: the raw convolution of
  finitely supported arguments is a coefficient of their product in the monoid algebra
  (`multiConvCoeff_eq_coeff_prod`, every arity), so the raw powers of the candidate are the cast
  of the computed powers (`multiConvCoeff_abar`, from the correctness of `evalFin`); the symbol
  bridge `rawSymbol (centreSymbol …) = toC ∘ pairCoeff symFin`, whose support in the band
  `headF B` follows from the band of the candidate (`coeff_powFin_eq_zero`, structural); the
  coefficients of `G ā` and the head double sum;
* **the certificate** `MonoFourierLeafQ.cert` and the **soundness theorem**
  `MonoFourierLeafQ.cert_spec`: the `Y₀` bound, the squared `Z₁` inequality for every tail factor
  `x` with `(x²)⁻¹ ≤ tailInvSqQ`, `U² + t² ≤ Kc²` for every tail constant `t` with `t² ≤ T2c`,
  `‖ā‖ ≤ rhoC`, `0 ≤ Z1c` and `0 ≤ Kc`, in the shape the family's existence theorems consume.

The radii inequality with the curvature `Z₂(r) = (e + 1) K H_e(ρ + r, ρ)` is one division-free
rational inequality (`generalRadiiPolynomial_powDivDiff_neg_of_Q` of
`Certification/RadiiPolynomialQ.lean`).

The finite checks evaluate `wQ` and `sQ` at the listed indices only; the casts `hw`, `hsQ`, the
tail facts of the symbol (nonvanishing off the head, the tail bound `t² ≤ T2c`, the tail factor)
and the support of the forcing stay with the consuming theorem.
-/

open scoped ENNReal NNReal

namespace RadiiPolynomial.Certification.Fourier.Monomial

open MvPolyBridge

/-! ### A. The rational leaf and its obligations -/

section Leaf

/-- **The exact rational leaf** of a Fourier certificate of degree `e + 1` on the head
`|n| ≤ N`: the head record (its band `B` is the band of the symbol `β = (e + 1) · ā^{⋆e}`), the
exponent `e`, the band `|n| ≤ A` of the candidate, the forcing mirror, rational upper bounds
`sQ n` of the fibre sums `S_{e+1}(n)` (read at the head indices), the `Y₀` constant, an upper
bound `T2c` of the square of the tail constant, the constant `Kc` of the nonlinearity, the
centre radius `rhoC` and the chunks of the `Y₀` residual and of the head double sum (each with its
generated upper bound). The chunks are an engineering choice; `Checks` verifies that they cover
the index lists. -/
structure MonoFourierLeafQ extends HeadFourierLeafQ where
  /-- The degree is `e + 1`. -/
  e : ℕ
  /-- The band of the candidate is `|n| ≤ A`. -/
  A : ℕ
  /-- The forcing mirror. -/
  forcQ : ℤ → ℚ × ℚ
  /-- Upper bounds of the fibre sums `S_{e+1}(n)` at the head indices. -/
  sQ : ℤ → ℚ
  /-- The `Y₀` constant of record. -/
  Y0c : ℚ
  /-- An upper bound of the square of the tail constant. -/
  T2c : ℚ
  /-- The constant of record of the nonlinearity. -/
  Kc : ℚ
  /-- The centre radius of record. -/
  rhoC : ℚ
  /-- The `Y₀` chunks of the residual list with their upper bounds. -/
  y0Parts : List (List ℤ × ℚ)
  /-- The chunks of `idx N` of the head double sum with their upper bounds. -/
  uParts : List (List ℤ × ℚ)

namespace MonoFourierLeafQ

variable (L : MonoFourierLeafQ)

/-- **The candidate as exact finite data**: the atoms `(n, ā_n)` over the Gaussian rationals on
the band list `idx A`. -/
def abarFin : FinCoeff ℤ GaussianRat := FinCoeff.ofFun (idx L.A) fun n => toG (L.abarQ n)

/-- **The centre power** `ā^{⋆j}`: the exact finite evaluation of `X^j` at the candidate. -/
def powFin (j : ℕ) : FinCoeff ℤ GaussianRat :=
  ((CompPoly.X 0 : CompPoly 1) ^ j).evalFin (algebraMap ℚ GaussianRat) ![L.abarFin]

/-- **The symbol** `β = (e + 1) · ā^{⋆e}`: the exact finite evaluation of `(e + 1) X^e` at the
candidate. -/
def symFin : FinCoeff ℤ GaussianRat :=
  (CompPoly.smul ((L.e + 1 : ℕ) : ℚ) ((CompPoly.X 0 : CompPoly 1) ^ L.e)).evalFin
    (algebraMap ℚ GaussianRat) ![L.abarFin]

/-- The residual radius `max N ((e + 1) A)`: the residual vanishes off `|n| ≤ resN`. -/
def resN : ℕ := max L.N ((L.e + 1) * L.A)

/-- The raw residual `F_n(ā) = μ_n ā_n − P_n − g_n` at computed power data `P` (the leaf reads it
at `P = powFin (e + 1)`, the power `ā^{⋆(e+1)}`). -/
def residQ (P : FinCoeff ℤ GaussianRat) (n : ℤ) : ℚ × ℚ :=
  csub (csub (cmul (L.muQ n) (L.abarQ n)) (pairCoeff P n)) (L.forcQ n)

/-- The coefficients of `G ā`: `∑_j M_nj F_j(ā)` on the head, `F_n(ā)/μ_n` off it (at computed
power data `P`). -/
def GQ (P : FinCoeff ℤ GaussianRat) (n : ℤ) : ℚ × ℚ :=
  if -(L.N : ℤ) ≤ n ∧ n ≤ L.N then csum (idx L.N) (fun j => cmul (L.MQ n j) (L.residQ P j))
  else cmul (cinv (L.muQ n)) (L.residQ P n)

/-- The `Y₀` summand `‖coeff (G ā) n‖² w_n²` (EXACT, at computed power data `P`). -/
def y0Term (P : FinCoeff ℤ GaussianRat) (n : ℤ) : ℚ := cnormSq (L.GQ P n) * L.wQ n ^ 2

/-- The row `∑_n |M_in|² w_i² sQ_n / w_n²` of the head double sum (EXACT moduli, UPPER through
`sQ`). -/
def urowSqQ (i : ℤ) : ℚ :=
  qsum (idx L.N) fun n => cnormSq (L.MQ i n) * L.wQ i ^ 2 / L.wQ n ^ 2 * L.sQ n

/-- The squared centre norm `∑_{|n| ≤ N} |ā_n|² w_n²` (EXACT). -/
def rhoSqQ : ℚ := qsum (idx L.N) fun n => cnormSq (L.abarQ n) * L.wQ n ^ 2

/-- **The leaf obligations** (ONE conjunction, decided by `decide +kernel`): the obligations of
the linear part at the symbol mirror `pairCoeff symFin`, the band of the candidate and
`e A ≤ B`, the chunk coverage of the residual and head lists, the `Y₀` combination,
`U² + T2c ≤ Kc²`, the centre norm and the nonnegativity of the constants. -/
abbrev Checks : Prop :=
  L.toHeadFourierLeafQ.ChecksZ (pairCoeff L.symFin) ∧
  (∀ n ∈ idx L.N, (L.A : ℤ) < |n| → L.abarQ n = (0, 0)) ∧
  L.e * L.A ≤ L.B ∧
  idx L.resN = (L.y0Parts.map Prod.fst).flatten ∧
  idx L.N = (L.uParts.map Prod.fst).flatten ∧
  (L.y0Parts.map Prod.snd).sum ≤ L.Y0c ^ 2 ∧
  (L.uParts.map Prod.snd).sum + L.T2c ≤ L.Kc ^ 2 ∧
  L.rhoSqQ ≤ L.rhoC ^ 2 ∧
  0 ≤ L.Y0c ∧ 0 ≤ L.Kc ∧ 0 ≤ L.rhoC

/-- **The per-chunk obligations**: those of the linear part at the symbol mirror
`pairCoeff symFin`, and each `Y₀` part at the power `powFin (e + 1)` and each part of the head
double sum is at most its bound. The symbol and the power enter as computed data, evaluated once
per check. -/
abbrev ChunkChecks : Prop :=
  L.toHeadFourierLeafQ.ChunkChecksZ (pairCoeff L.symFin) ∧
  (∀ p ∈ L.y0Parts, qsum p.1 (L.y0Term (L.powFin (L.e + 1))) ≤ p.2) ∧
  (∀ p ∈ L.uParts, qsum p.1 L.urowSqQ ≤ p.2)

end MonoFourierLeafQ

end Leaf

/-! ### B. The exact evaluation of the candidate -/

section Evaluation

open FinCoeff

namespace MonoFourierLeafQ

variable (L : MonoFourierLeafQ)

/-- The candidate data vanish off the band list (structural). -/
theorem coeff_abarFin_eq_zero {n : ℤ} (hn : (L.A : ℤ) < |n|) : L.abarFin.coeff n = 0 := by
  rw [abarFin, coeff_ofFun (nodup_idx _), ite_eq_right fun h => by
    have := mem_idx.1 h
    rcases lt_abs.1 hn with h' | h' <;> omega]

/-- **The interpretation of the centre power** in the monoid algebra `GaussianRat[ℤ]` is the
`j`-th power of the interpretation of the candidate (the correctness of `evalFin`). -/
theorem toAddMonoidAlgebra_powFin (j : ℕ) :
    (L.powFin j).toAddMonoidAlgebra = L.abarFin.toAddMonoidAlgebra ^ j := by
  rw [powFin, CompPoly.toAddMonoidAlgebra_evalFin, CompPoly.toMvPoly_pow,
    show (CompPoly.X 0 : CompPoly 1).toMvPoly = MvPolynomial.X 0 from rfl, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_X]
  rfl

/-- **The support of the centre power**: `(ā^{⋆j})_n = 0` for `|n| > j A` (structural, every
`n`). -/
theorem coeff_powFin_eq_zero (j : ℕ) {n : ℤ} (hn : ((j * L.A : ℕ) : ℤ) < |n|) :
    (L.powFin j).coeff n = 0 := by
  rw [← coeff_toAddMonoidAlgebra, toAddMonoidAlgebra_powFin]
  induction j generalizing n with
  | zero =>
    rw [pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right]
    rintro rfl
    simp only [zero_mul, Nat.cast_zero, abs_zero, lt_self_iff_false] at hn
  | succ j ih =>
    rw [pow_succ, coeff_mul_eq_sum_of_support_subset _ _ subset_rfl]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : |k| ≤ ((j * L.A : ℕ) : ℤ) := not_lt.1 fun h => Finsupp.mem_support_iff.1 hk (ih h)
    rw [coeff_toAddMonoidAlgebra, L.coeff_abarFin_eq_zero, mul_zero]
    have hc : (((j + 1) * L.A : ℕ) : ℤ) = ((j * L.A : ℕ) : ℤ) + L.A := by push_cast; ring
    rw [hc] at hn
    generalize ((j * L.A : ℕ) : ℤ) = X at hn hk'
    rw [abs_le] at hk'
    rcases lt_abs.1 hn with h | h
    · exact lt_abs.2 (Or.inl (by omega))
    · exact lt_abs.2 (Or.inr (by omega))

/-- **The symbol mirror** is `(e + 1)` times the power `ā^{⋆e}` (structural). -/
theorem pairCoeff_symFin (n : ℤ) :
    pairCoeff L.symFin n = cscale ((L.e + 1 : ℕ) : ℚ) (pairCoeff (L.powFin L.e) n) := by
  rw [pairCoeff, pairCoeff, show L.symFin = algebraMap ℚ GaussianRat ((L.e + 1 : ℕ) : ℚ) •
    L.powFin L.e from rfl, coeff_smul]
  refine Prod.ext ?_ ?_
  · simp only [ofG, cscale, GaussianRat.re_mul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im, zero_mul, sub_zero]
  · simp only [ofG, cscale, GaussianRat.im_mul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im, zero_mul, add_zero]

end MonoFourierLeafQ

end Evaluation

noncomputable section

open RadiiPolynomial RadiiPolynomial.WeightedLp RadiiPolynomial.WeightedLp.Bilateral
  RadiiPolynomial.Fourier.IkData RadiiPolynomial.Fourier.Monomial
open RadiiPolynomial.Fourier (rawA coeff_headOfRaw)

/-- The carrier `ℓ²_m(ℤ; ℂ)` of a weight `m`. -/
local notation "X[" m "]" => WeightedLp ℤ (WeightedScalar ℂ m) 2

/-! ### C. The leaf as complex objects -/

namespace MonoFourierLeafQ

variable (L : MonoFourierLeafQ)

section Data

variable {m : ℤ → ℝ} [PosWeight m]

/-- **The band of the candidate**: `ā` vanishes off `|n| ≤ A` (the band clause). -/
theorem abar_supp_band (hL : L.Checks) : ∀ k ∉ headF L.A, coeff (L.abar m) k = 0 := fun k hk => by
  rw [L.coeff_abar]
  by_cases h : k ∈ idx L.N
  · have hA : (L.A : ℤ) < |k| := lt_abs.2 (by rw [Finset.mem_Icc] at hk; omega)
    rw [hL.2.1 k h hA, toC_zero]
  · rw [L.abarQ_eq_zero fun h' => h (mem_idx.2 (Finset.mem_Icc.1 h')), toC_zero]

/-- The candidate data are the coefficients of the candidate (the band clause). -/
theorem coeff_abarFin (hL : L.Checks) (n : ℤ) : L.abarFin.coeff n = toG (L.abarQ n) := by
  refine FinCoeff.coeff_ofFun_of_notMem (nodup_idx _) (fun k hk => ?_) n
  have hA : (L.A : ℤ) < |k| := by
    rw [mem_idx] at hk
    rcases le_or_gt 0 k with h | h
    · exact lt_abs.2 (Or.inl (by omega))
    · exact lt_abs.2 (Or.inr (by omega))
  by_cases h : k ∈ idx L.N
  · rw [hL.2.1 k h hA, toG_zero]
  · rw [L.abarQ_eq_zero fun h' => h (mem_idx.2 (Finset.mem_Icc.1 h')), toG_zero]

/-- **The power bridge**: the raw `j`-fold convolution of the candidate is the cast of the computed
power (every `j`, every `n`; the correctness of `evalFin` and `multiConvCoeff_eq_coeff_prod`
through the coefficientwise embedding `GaussianRat[ℤ] → ℂ[ℤ]`). -/
theorem multiConvCoeff_abar (hL : L.Checks) (j : ℕ) (n : ℤ) :
    multiConvCoeff (fun _ : Fin j => L.abar m) n = toC (pairCoeff (L.powFin j) n) := by
  let Φ := AddMonoidAlgebra.mapRingHom ℤ (GaussianRat.toComplex : GaussianRat →+* ℂ)
  rw [multiConvCoeff_eq_coeff_prod (fun _ => L.abar m) (fun _ => Φ L.abarFin.toAddMonoidAlgebra)
      (fun _ k => by
        rw [AddMonoidAlgebra.coeff_mapRingHom, FinCoeff.coeff_toAddMonoidAlgebra,
          L.coeff_abarFin hL, L.coeff_abar]
        exact (toComplex_toG _).symm),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_pow, ← toAddMonoidAlgebra_powFin,
    AddMonoidAlgebra.coeff_mapRingHom, FinCoeff.coeff_toAddMonoidAlgebra, pairCoeff, toC_ofG]
  rfl

/-- **The symbol bridge**: the raw coefficients of `β = (e + 1) · ā^{⋆e}` are the symbol mirror
`pairCoeff symFin`. -/
theorem rawSymbol_centreSymbol_abar (hL : L.Checks) (l : ℤ) :
    rawSymbol (centreSymbol (headF L.N) (L.abar m) (L.abar_supp m) L.e) l =
      toC (pairCoeff L.symFin l) := by
  rw [rawSymbol_centreSymbol, L.multiConvCoeff_abar hL, pairCoeff_symFin, toC_cscale,
    Rat.cast_natCast]

end Data

/-- **The band of `β`**: the symbol mirror vanishes off `|l| ≤ B` (from `e A ≤ B`). -/
theorem pairCoeff_symFin_eq_zero (hL : L.Checks) :
    ∀ l ∉ headF L.B, pairCoeff L.symFin l = (0, 0) := fun l hl => by
  have hB : ((L.e * L.A : ℕ) : ℤ) < |l| := by
    have h' : ((L.e * L.A : ℕ) : ℤ) ≤ L.B := by exact_mod_cast hL.2.2.1
    refine lt_abs.2 ?_
    rw [Finset.mem_Icc] at hl
    omega
  rw [pairCoeff_symFin, pairCoeff, L.coeff_powFin_eq_zero L.e hB, ofG_zero]
  exact Prod.ext (mul_zero _) (mul_zero _)

/-- The symbol mirror vanishes off the head (from `B ≤ N`). -/
theorem pairCoeff_symFin_eq_zero_of_notMem_head (hL : L.Checks) :
    ∀ l ∉ headF L.N, pairCoeff L.symFin l = (0, 0) :=
  fun l hl => L.pairCoeff_symFin_eq_zero hL l fun h => hl (Finset.Icc_subset_Icc
    (neg_le_neg (by exact_mod_cast hL.1.1)) (by exact_mod_cast hL.1.1) h)

section Residual

variable {m : ℤ → ℝ} [PosWeight m]

/-- The raw Fourier map of degree `e + 1` at the candidate is the mirror residual. -/
theorem rawF_abar (hL : L.Checks) {μ : ℤ → ℂ} (hμ : ∀ n, μ n = toC (L.muQ n)) {g : X[m]}
    (hg : ∀ n, coeff g n = toC (L.forcQ n)) (j : ℤ) :
    rawF (L.e + 1) μ g (L.abar m) j = toC (L.residQ (L.powFin (L.e + 1)) j) := by
  rw [rawF, hμ, L.coeff_abar, L.multiConvCoeff_abar hL, hg, residQ, toC_csub, toC_csub, toC_cmul]

/-- **The coefficients of `G ā`** are the mirror `GQ` (the coefficient identity `coeff_G`, with
the forcing support and the nonvanishing tail symbol). -/
theorem coeff_G_abar_eq (hL : L.Checks) {μ : ℤ → ℂ} (hμ : ∀ n, μ n = toC (L.muQ n)) {g : X[m]}
    (hg : ∀ n, coeff g n = toC (L.forcQ n)) (hgs : ∀ k ∉ headF L.N, coeff g k = 0)
    (hμ0 : ∀ k ∉ headF L.N, μ k ≠ 0) (hS : ∀ n, Summable (fibreRatioSq m (L.e + 1) n)) {T : ℝ}
    (hT : ∀ n, ‖tailSymbol ((headF L.N : Finset ℤ) : Set ℤ) μ n‖ *
      √(∑' k, fibreRatioSq m (L.e + 1) n k) ≤ T) (n : ℤ) :
    coeff (G hS (headF L.N) μ hT (L.Mop m) g (L.abar m)) n =
      toC (L.GQ (L.powFin (L.e + 1)) n) := by
  have h := congrFun (coeff_G hS (headF L.N) μ hT (L.Mop m) g hgs hμ0 (L.abar m)) n
  rw [h, rawA, HeadFourierLeafQ.Mop, coeff_finMatrixCLM, GQ]
  by_cases hn : n ∈ headF L.N
  · rw [ite_eq_left hn, ite_eq_left (Finset.mem_Icc.1 hn), tailSymbol_of_mem (Finset.mem_coe.2 hn),
      zero_mul, add_zero, toC_csum, ← sum_headF_eq_list]
    exact Finset.sum_congr rfl fun j hj => by
      rw [coeff_headOfRaw, ite_eq_left hj, L.rawF_abar hL hμ hg, toC_cmul]
  · rw [ite_eq_right hn, ite_eq_right fun h' => hn (Finset.mem_Icc.2 h'),
      tailSymbol_of_notMem fun h' => hn (Finset.mem_coe.1 h'), zero_add, L.rawF_abar hL hμ hg,
      hμ, toC_cmul, toC_cinv]

/-- **The centre norm** `‖ā‖ ≤ rhoC` (the exact squared norm against `rhoC²`). -/
theorem norm_abar_le (hL : L.Checks) (hw : ∀ n, m n = (L.wQ n : ℝ)) :
    ‖L.abar m‖ ≤ (L.rhoC : ℝ) := by
  have h : ‖L.abar m‖ ^ 2 = (L.rhoSqQ : ℝ) := by
    rw [norm_sq_eq_tsum, tsum_eq_sum (s := headF L.N) fun n hn => by
        rw [norm_apply_eq, L.abar_supp m n hn, norm_zero, zero_mul, sq, zero_mul],
      rhoSqQ, cast_qsum, ← sum_headF_eq_list]
    exact Finset.sum_congr rfl fun n _ => by
      rw [norm_apply_eq, WeightedScalar.fiberTrivialization_weight, mul_pow, L.coeff_abar,
        sq_norm_toC, hw, Rat.cast_mul, Rat.cast_pow]
  obtain ⟨-, -, -, -, -, -, -, hρ, -, -, hρ0⟩ := hL
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by exact_mod_cast hρ0) two_ne_zero).1
    (h.trans_le (by exact_mod_cast hρ))

end Residual

/-! ### D. The bounds, the certificate and its soundness -/

section Bounds

variable {m : ℤ → ℝ} [PosWeight m]

/-- **The `Y₀` bound** `‖G ā‖ ≤ Y0c`: the residual is the finite sum over `|n| ≤ resN` of the
mirror summands, bounded by the chunk bounds. -/
theorem Y0_le (hL : L.Checks) (hC : L.ChunkChecks) (hw : ∀ n, m n = (L.wQ n : ℝ))
    {μ : ℤ → ℂ} (hμ : ∀ n, μ n = toC (L.muQ n)) {g : X[m]} (hg : ∀ n, coeff g n = toC (L.forcQ n))
    (hgs : ∀ k ∉ headF L.N, coeff g k = 0) (hμ0 : ∀ k ∉ headF L.N, μ k ≠ 0)
    (hS : ∀ n, Summable (fibreRatioSq m (L.e + 1) n)) {T : ℝ}
    (hT : ∀ n, ‖tailSymbol ((headF L.N : Finset ℤ) : Set ℤ) μ n‖ *
      √(∑' k, fibreRatioSq m (L.e + 1) n k) ≤ T) :
    ‖G hS (headF L.N) μ hT (L.Mop m) g (L.abar m)‖ ≤ (L.Y0c : ℝ) := by
  have hR : (((L.e + 1) * L.A : ℕ) : ℤ) ≤ L.resN := by exact_mod_cast le_max_right _ _
  have hpow : ∀ n ∉ headF L.resN, multiConvCoeff (fun _ : Fin (L.e + 1) => L.abar m) n = 0 :=
    fun n hn => by
      rw [Finset.mem_Icc] at hn
      rw [L.multiConvCoeff_abar hL, pairCoeff, L.coeff_powFin_eq_zero _ (lt_abs.2 (by omega)),
        ofG_zero, toC_zero]
  have hsub : headF L.N ⊆ headF L.resN :=
    Finset.Icc_subset_Icc (neg_le_neg (by exact_mod_cast le_max_left _ _))
      (by exact_mod_cast le_max_left _ _)
  have hval : ‖G hS (headF L.N) μ hT (L.Mop m) g (L.abar m)‖ ^ 2 =
      ((qsum (idx L.resN) (L.y0Term (L.powFin (L.e + 1))) : ℚ) : ℝ) := by
    rw [norm_sq_G_abar hS (headF L.N) μ hT (L.Mop m) g (L.hPM m) (L.abar_supp m) hpow,
      Finset.union_eq_right.2 hsub, sum_headF_eq_list, cast_qsum]
    congr 1
    refine List.map_congr_left fun n _ => ?_
    rw [L.coeff_G_abar_eq hL hμ hg hgs hμ0 hS hT, sq_norm_toC, y0Term, Rat.cast_mul, Rat.cast_pow,
      hw]
  obtain ⟨-, -, -, hcov, -, hY, -, -, hY0, -, -⟩ := hL
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by exact_mod_cast hY0) two_ne_zero).1
    (hval.trans_le (by exact_mod_cast (qsum_le_of_parts hcov hC.2.1).trans hY))

/-- **The head double sum** `∑_{i,n ∈ F} (m_i ‖M_in‖ √S_{e+1}(n) / m_n)² ≤ ∑ parts`, under the
upper bounds `S_{e+1}(n) ≤ sQ n` on the head. -/
theorem U_le (hL : L.Checks) (hC : L.ChunkChecks) (hw : ∀ n, m n = (L.wQ n : ℝ))
    (hsQ : ∀ n ∈ headF L.N, ∑' k, fibreRatioSq m (L.e + 1) n k ≤ L.sQ n) :
    ∑ i ∈ headF L.N, ∑ n ∈ headF L.N,
      (m i * ‖matrixOf (L.Mop m) i n‖ * √(∑' k, fibreRatioSq m (L.e + 1) n k) / m n) ^ 2 ≤
      (((L.uParts.map Prod.snd).sum : ℚ) : ℝ) := by
  refine le_trans ?_ (show ((qsum (idx L.N) L.urowSqQ : ℚ) : ℝ) ≤
      (((L.uParts.map Prod.snd).sum : ℚ) : ℝ) by
    exact_mod_cast qsum_le_of_parts hL.2.2.2.2.1 hC.2.2)
  rw [cast_qsum, ← sum_headF_eq_list]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [urowSqQ, cast_qsum, ← sum_headF_eq_list]
  refine Finset.sum_le_sum fun n hn => ?_
  have hS0 : 0 ≤ ∑' k, fibreRatioSq m (L.e + 1) n k := tsum_nonneg fun _ => sq_nonneg _
  rw [L.matrixOf_Mop, div_pow, mul_pow, mul_pow, Real.sq_sqrt hS0, hw i, hw n, Rat.cast_mul,
    Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_pow, ← sq_norm_toC]
  refine le_of_eq_of_le (by ring : _ = ‖toC (L.MQ i n)‖ ^ 2 * (L.wQ i : ℝ) ^ 2 /
    (L.wQ n : ℝ) ^ 2 * ∑' k, fibreRatioSq m (L.e + 1) n k) ?_
  exact mul_le_mul_of_nonneg_left (hsQ n hn) (by positivity)

/-- The sum of the head parts is nonnegative (it bounds a sum of squares). -/
theorem uParts_sum_nonneg (hL : L.Checks) (hC : L.ChunkChecks) (hw : ∀ n, m n = (L.wQ n : ℝ))
    (hsQ : ∀ n ∈ headF L.N, ∑' k, fibreRatioSq m (L.e + 1) n k ≤ L.sQ n) :
    (0 : ℝ) ≤ (((L.uParts.map Prod.snd).sum : ℚ) : ℝ) :=
  (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans
    (L.U_le hL hC hw hsQ)

variable (hm : Moderate m m 1)

/-- **The certificate of the leaf**: the candidate `L.abar m`, the head matrix `L.Mop m`, the
numbers `Z₀ = Z0c`, `H = √(RmC CmC)`, `U = √(∑ head parts)` and their bounds at the symbol
`β = (e + 1) · ā^{⋆e}`, under the leaf obligations, the bridges `m = wQ`, `μ = toC ∘ muQ` and
the upper bounds `S_{e+1}(n) ≤ sQ n` on the head. -/
def cert (hL : L.Checks) (hC : L.ChunkChecks) (hw : ∀ n, m n = (L.wQ n : ℝ)) {μ : ℤ → ℂ}
    (hμ : ∀ n, μ n = toC (L.muQ n))
    (hsQ : ∀ n ∈ headF L.N, ∑' k, fibreRatioSq m (L.e + 1) n k ≤ L.sQ n) :
    Cert (headF L.N) μ hm L.e where
  abar := L.abar m
  M := L.Mop m
  Z₀ := L.Z0c
  H := √((L.RmC : ℝ) * L.CmC)
  U := √((((L.uParts.map Prod.snd).sum : ℚ) : ℝ))
  abar_supp := L.abar_supp m
  hPM := L.hPM m
  hZ₀ := L.Z0_le hm hL.1 hC.1 hw hμ (L.rawSymbol_centreSymbol_abar hL)
  hH := L.H_le hm hL.1 hC.1 hw (L.rawSymbol_centreSymbol_abar hL)
    (L.pairCoeff_symFin_eq_zero hL)
  hU := by
    rw [Real.sq_sqrt (L.uParts_sum_nonneg hL hC hw hsQ)]
    exact L.U_le hL hC hw hsQ

/-- **THE SOUNDNESS THEOREM of the adapter**: under the leaf obligations, the bridges `m = wQ`,
`μ = toC ∘ muQ`, `coeff g = toC ∘ forcQ`, the upper bounds `S_{e+1}(n) ≤ sQ n` on the head, the
forcing support and the nonvanishing tail symbol, the certificate `L.cert` satisfies, at every
pair `hS`, `hT` of the family, the `Y₀` bound `‖G ā‖ ≤ Y0c`, the squared `Z₁` inequality
`H² + (‖β‖ / x)² ≤ Z1c²` for every tail factor `x` with `(x²)⁻¹ ≤ tailInvSqQ`, the inequality
`U² + t² ≤ Kc²` for every tail constant `t` with `t² ≤ T2c`, the centre bound `‖ā‖ ≤ rhoC`, and
`0 ≤ Z1c`, `0 ≤ Kc`: the bound hypotheses of the family's existence theorems at `K = Kc`,
`ρ = rhoC`. -/
theorem cert_spec (hL : L.Checks) (hC : L.ChunkChecks) (hw : ∀ n, m n = (L.wQ n : ℝ))
    {μ : ℤ → ℂ} (hμ : ∀ n, μ n = toC (L.muQ n))
    (hsQ : ∀ n ∈ headF L.N, ∑' k, fibreRatioSq m (L.e + 1) n k ≤ L.sQ n) {g : X[m]}
    (hg : ∀ n, coeff g n = toC (L.forcQ n)) (hgs : ∀ k ∉ headF L.N, coeff g k = 0)
    (hμ0 : ∀ k ∉ headF L.N, μ k ≠ 0) (hS : ∀ n, Summable (fibreRatioSq m (L.e + 1) n)) {T : ℝ}
    (hT : ∀ n, ‖tailSymbol ((headF L.N : Finset ℤ) : Set ℤ) μ n‖ *
      √(∑' k, fibreRatioSq m (L.e + 1) n k) ≤ T) :
    ‖G hS (headF L.N) μ hT (L.cert hm hL hC hw hμ hsQ).M g (L.cert hm hL hC hw hμ hsQ).abar‖ ≤
        (L.Y0c : ℝ) ∧
      (∀ x : ℝ, (x ^ 2)⁻¹ ≤ (L.tailInvSqQ : ℝ) →
        (L.cert hm hL hC hw hμ hsQ).H ^ 2 + (‖centreSymbol (headF L.N)
          (L.cert hm hL hC hw hμ hsQ).abar (L.cert hm hL hC hw hμ hsQ).abar_supp L.e‖ / x) ^ 2 ≤
          (L.Z1c : ℝ) ^ 2) ∧
      (∀ t : ℝ, t ^ 2 ≤ (L.T2c : ℝ) →
        (L.cert hm hL hC hw hμ hsQ).U ^ 2 + t ^ 2 ≤ (L.Kc : ℝ) ^ 2) ∧
      ‖(L.cert hm hL hC hw hμ hsQ).abar‖ ≤ (L.rhoC : ℝ) ∧
      (0 : ℝ) ≤ L.Z1c ∧ (0 : ℝ) ≤ L.Kc := by
  obtain ⟨⟨-, -, -, -, -, -, hZ1c, -, -, -, -⟩, -, -, -, -, -, hK, -, -, hK0, -⟩ := id hL
  refine ⟨L.Y0_le hL hC hw hμ hg hgs hμ0 hS hT,
    L.toHeadFourierLeafQ.Z1_sq_le hL.1 hw (L.rawSymbol_centreSymbol_abar hL)
      (L.pairCoeff_symFin_eq_zero_of_notMem_head hL), fun t ht => ?_, L.norm_abar_le hL hw,
    by exact_mod_cast hZ1c, by exact_mod_cast hK0⟩
  rw [show (L.cert hm hL hC hw hμ hsQ).U ^ 2 = (((L.uParts.map Prod.snd).sum : ℚ) : ℝ) from
    Real.sq_sqrt (L.uParts_sum_nonneg hL hC hw hsQ)]
  have hK' : ((((L.uParts.map Prod.snd).sum + L.T2c : ℚ)) : ℝ) ≤ ((L.Kc ^ 2 : ℚ) : ℝ) :=
    Rat.cast_le.2 hK
  rw [Rat.cast_add, Rat.cast_pow] at hK'
  linarith

end Bounds

end MonoFourierLeafQ

end

end RadiiPolynomial.Certification.Fourier.Monomial
