import RadiiPolynomial.Certification.IVP.Chebyshev.Kernel.Cached
import RadiiPolynomial.Certification.IVP.Chebyshev.Kernel.Face

/-!
# A Chebyshev certificate computed from the field and the centre

A caller of `ChebyshevData.certifyK` supplies a finite head, the ten numbers of `ChebCertQ` and one
leakage cap for each pair of components. This module computes all of them.

* `IVP.HeadData.forChebyshev`: the head from the polynomial field, a rational centre and the weight.
  Its two matrices are proposals: the certificate checks what they give.
* `ChebCertQ.ofHead`, `ChebCertQ.Accepts`: the numbers of any finite head, and the two inequalities
  that remain to be decided. The bound of the finite defect is an argument; `defectCap` gives one.
* `checksK_ofHead`: for a positive weight and a `Z₀` that satisfies the defect clause, an accepted
  record satisfies `ChebCertQ.ChecksK`.
-/

open RadiiPolynomial MvPolyBridge RadiiPolynomial.Certification.Rational

namespace ChebyshevIVP

variable {L N : ℕ}

/-! ## The finite head -/

/-- The nearest multiple of `1 / D`. -/
private def nearest (D : ℕ) (x : ℚ) : ℚ := (((D : ℚ) * x + 1 / 2).floor : ℚ) / D

/-- The block columns in the head, computed once. -/
private def store (N : ℕ) (g : Fin L → Fin L → ℕ → Array ℚ) :
    Vector (Vector (Vector (Array ℚ) (N + 1)) L) L :=
  Vector.ofFn fun l => Vector.ofFn fun j => Vector.ofFn fun k => g l j k

/-- Read a stored block column. Columns beyond the head are empty. -/
private def column (t : Vector (Vector (Vector (Array ℚ) (N + 1)) L) L) (l j : Fin L) (k : ℕ) :
    Array ℚ :=
  if h : k < N + 1 then t[l][j][k] else #[]

/-- The finite head of the field `f` at a rational centre, for the weight `ρ` and `N + 1` modes in
each component. The comparison columns are the exact finite Jacobian. The return columns are the
inverse that `proposeInverse` gives for the comparison rounded to denominator `solveDen`, rounded to
denominator `storeDen`. If the elimination finds no pivot, the return matrix is zero.

A centre row shorter than `N + 1` is padded with zeros here, so the number of modes is chosen apart
from the length of the centre. A longer row does not satisfy `hfit`, which is checked by evaluation
at the call: a coefficient of the centre is never dropped (`forChebyshev_abar_Q_getD`).

An error `δ` in one entry costs at most `δ * ρ ^ N` in the weighted norm when `1 ≤ ρ`. The default
denominators are proportional to `ρ ^ N`, so this cost does not depend on the weight: rounding one
entry costs at most `2⁻²⁵` in the comparison and `2⁻³¹` in the return matrix. The number of entries
in a column is not compensated. Soundness does not depend on the denominators. -/
def _root_.IVP.HeadData.forChebyshev (N : ℕ) (f : Fin L → CompPoly L) (centre : Fin L → Array ℚ)
    (ρ : ℚ) (hfit : ∀ l, (centre l).size ≤ N + 1 := by decide +kernel)
    (solveDen : ℕ := 2 ^ 24 * ⌈ρ ^ N⌉₊) (storeDen : ℕ := 2 ^ 30 * ⌈ρ ^ N⌉₊) : IVP.HeadData L N :=
  let padded := fun l => centre l ++ Array.replicate (N + 1 - (centre l).size) 0
  let r := Cached.rows f padded
  let comparison := store N (Cached.comparisonColumns r N)
  let inverse := (proposeInverse N (fun l j k => (column comparison l j k).map (nearest solveDen))
    (nearest storeDen)).getD #[]
  let returned := store N (columnsOfArray N inverse)
  { A_col := column returned
    DF_col := column comparison
    abar_Q := padded
    ν_q := ρ
    habar_size := fun l => by
      rw [Array.size_append, Array.size_replicate, Nat.add_sub_cancel' (hfit l)] }

/-- The generated head stores the given centre: every coefficient is read back, and a coefficient
that the centre does not have is zero. -/
theorem _root_.IVP.HeadData.forChebyshev_abar_Q_getD (f : Fin L → CompPoly L)
    (centre : Fin L → Array ℚ) (ρ : ℚ) (hfit : ∀ l, (centre l).size ≤ N + 1) (solveDen storeDen : ℕ)
    (l : Fin L) (k : ℕ) :
    ((IVP.HeadData.forChebyshev N f centre ρ hfit solveDen storeDen).abar_Q l).getD k 0 =
      (centre l).getD k 0 := by
  change (centre l ++ Array.replicate (N + 1 - (centre l).size) 0).getD k 0 = _
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.getElem?_replicate]
  split
  · rfl
  rename_i h
  rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)]
  split <;> rfl

/-! ## The finite defect -/

/-- Default grid for the finite defect at weight `ρ` with `N + 1` modes. An entry rounded by at most
`1 / S` costs at most `ρ ^ N / S` when `1 ≤ ρ`, that is at most `10⁻¹²` for this `S`. -/
def defectGrid (N : ℕ) (ρ : ℚ) : ℕ := 10 ^ 12 * ⌈ρ ^ N⌉₊

/-- The default grid is positive for a positive weight. -/
theorem defectGrid_pos {N : ℕ} {ρ : ℚ} (hρ : 0 < ρ) : 0 < defectGrid N ρ :=
  Nat.mul_pos (by norm_num) (Nat.ceil_pos.mpr (pow_pos hρ N))

/-- The weighted norm of the finite defect, with the absolute value of each entry rounded up to a
multiple of `1 / S`. -/
def defectCap [NeZero L] (S : ℕ) (q : IVP.HeadData L N) : ℚ :=
  finiteBlockMatrixNormQ L N (roundCols S q.A_col q.DF_col N) q.ν_q

/-- For a positive grid and a nonnegative weight, the computed defect bound satisfies the clause
`.exactCols` on the same grid. -/
theorem checksZ₀By_defectCap [NeZero L] {S : ℕ} (hS : 0 < S) (q : IVP.HeadData L N)
    (hν : 0 ≤ q.ν_q) : q.ChecksZ₀By .exactCols S (defectCap S q) :=
  ⟨hS, hν, le_rfl⟩

/-! ## The certificate numbers -/

/-- The largest component. -/
private def maximum [NeZero L] (g : Fin L → ℚ) : ℚ := Finset.univ.sup' Finset.univ_nonempty g

private theorem le_maximum [NeZero L] (g : Fin L → ℚ) (i : Fin L) : g i ≤ maximum g :=
  Finset.le_sup' g (Finset.mem_univ i)

/-- The leakage cap for a pair of components is the larger of the scaled column maximum through
`Mfar` and `rowA0Q` divided by `ρ ^ (Mfar + 1)`. For `ρ ≥ 1` the latter bounds every later scaled
column because the unscaled numerator is constant. The argument `r` is the cache
`Cached.rows f q.abar_Q`, which a caller binds once for all pairs. -/
def leakageCap (r : Cached.Rows L) (q : IVP.HeadData L N) (f : Fin L → CompPoly L) (l j : Fin L) :
    ℚ :=
  max (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (Mfar N f q.abar_Q + 1) =>
      Cached.colNormS r N q.A_col q.DF_col q.ν_q l j k / q.ν_q ^ (k : ℕ))
    (rowA0Q N q.A_col q.ν_q l j / q.ν_q ^ (Mfar N f q.abar_Q + 1))

private theorem colNormS_le_leakageCap (q : IVP.HeadData L N) (f : Fin L → CompPoly L)
    (hν : 0 < q.ν_q) (l j : Fin L) (k : ℕ) (hk : k < Mfar N f q.abar_Q + 1) :
    colNormS N q.A_col q.DF_col q.abar_Q q.ν_q f l j k ≤
      leakageCap (Cached.rows f q.abar_Q) q f l j * q.ν_q ^ k := by
  rw [← Cached.colNormS_eq]
  refine (div_le_iff₀ (pow_pos hν k)).mp (le_trans ?_ (le_max_left _ _))
  exact Finset.le_sup' (f := fun k : Fin (Mfar N f q.abar_Q + 1) =>
      Cached.colNormS (Cached.rows f q.abar_Q) N q.A_col q.DF_col q.ν_q l j k / q.ν_q ^ (k : ℕ))
    (Finset.mem_univ (⟨k, hk⟩ : Fin (Mfar N f q.abar_Q + 1)))

private theorem rowA0Q_le_leakageCap (q : IVP.HeadData L N) (f : Fin L → CompPoly L)
    (hν : 0 < q.ν_q) (l j : Fin L) :
    rowA0Q N q.A_col q.ν_q l j ≤
      leakageCap (Cached.rows f q.abar_Q) q f l j * q.ν_q ^ (Mfar N f q.abar_Q + 1) :=
  (div_le_iff₀ (pow_pos hν _)).mp (le_max_right _ _)

/-- The certificate computed from a finite head, the field `f` and the initial value `p`. The number
`Z₀` is a bound of the finite defect that the caller supplies. The radius is
`2 * Y₀ / (1 - Z₀ - Z₁)`, twice the zero of the linear part of the radii polynomial. The bound `B`
is computed at this radius. -/
def ChebCertQ.ofHead [NeZero L] (q : IVP.HeadData L N) (f : Fin L → CompPoly L) (p : Fin L → ℚ)
    (Z₀ : ℚ) : ChebCertQ L :=
  let r := Cached.rows f q.abar_Q
  let Y₀ := maximum fun l => Cached.Y₀Q r N q.A_col q.abar_Q q.ν_q f p l
  let R := SnormQ N q.abar_Q q.ν_q
  let K := maximum fun l => CompPoly.Chebyshev.derivativeBound (f l) R
  let ε := maximum fun l => ∑ j, leakageCap r q f l j
  let Z₁ := ε + q.ν_q / ((N : ℚ) + 1) * K
  let r₀ := 2 * Y₀ / (1 - Z₀ - Z₁)
  let C := TCnormF N q.A_col q.ν_q
  let B := maximum fun l => 2 * CompPoly.Chebyshev.derivativeLipschitzBound (f l)
    fun i => R i + 2 * r₀
  { Y₀ := Y₀, Z₀ := Z₀, Z₁ := Z₁, Z₂ := C * B, r₀ := r₀, R := R, K := K, ε := ε, C := C, B := B }

/-- The two inequalities that remain for a computed record: the radius is strictly positive, and the
radii polynomial is negative there. A centre with zero residual gives the radius zero, so its record
is refused. A record computed at a positive weight from a valid `Z₀` can only be accepted when
`N + 1` is larger than the weight times the derivative bound `K`.

Acceptance alone is no certificate. `checksK_ofHead` also assumes that the weight of the head is
positive and that `Z₀` satisfies the defect clause `IVP.HeadData.ChecksZ₀By`, and the analytic
theorem `ChebyshevData.certifyK` is stated for a weight of at least `1`. `Accepts` checks none of
these three conditions. -/
def ChebCertQ.Accepts (C : ChebCertQ L) : Prop :=
  0 < C.r₀ ∧ C.Z₂ * C.r₀ ^ 2 - (1 - C.Z₀ - C.Z₁) * C.r₀ + C.Y₀ < 0

/-- Acceptance of a record is decided by rational arithmetic. -/
instance ChebCertQ.instDecidableAccepts (C : ChebCertQ L) : Decidable C.Accepts :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **Soundness of the computed certificate.** If the weight of the head is positive, `Z₀` satisfies
the defect clause at the slot `s` and the grid `S`, and the computed record is accepted, then the
record satisfies `ChebCertQ.ChecksK` with the computed leakage caps. -/
theorem checksK_ofHead [NeZero L] (q : IVP.HeadData L N) (f : Fin L → CompPoly L) (p : Fin L → ℚ)
    {Z₀ : ℚ} {s : Z₀Slot} {S : ℕ} (hν : 0 < q.ν_q) (hZ : q.ChecksZ₀By s S Z₀)
    (h : (ChebCertQ.ofHead q f p Z₀).Accepts) :
    (ChebCertQ.ofHead q f p Z₀).ChecksK s S (leakageCap (Cached.rows f q.abar_Q) q f) q f p := by
  have hY (l : Fin L) : Y₀Q N q.A_col q.abar_Q q.ν_q f p l ≤ (ChebCertQ.ofHead q f p Z₀).Y₀ := by
    rw [← Cached.Y₀Q_eq]
    exact le_maximum (Cached.Y₀Q (Cached.rows f q.abar_Q) N q.A_col q.abar_Q q.ν_q f p) l
  exact ⟨hZ, hY, fun _ => le_rfl,
    le_maximum fun l => CompPoly.Chebyshev.derivativeBound (f l) (ChebCertQ.ofHead q f p Z₀).R,
    colNormS_le_leakageCap q f hν, rowA0Q_le_leakageCap q f hν,
    le_maximum fun l => ∑ j, leakageCap (Cached.rows f q.abar_Q) q f l j, le_rfl, le_rfl,
    le_maximum fun l => 2 * CompPoly.Chebyshev.derivativeLipschitzBound (f l)
      fun i => (ChebCertQ.ofHead q f p Z₀).R i + 2 * (ChebCertQ.ofHead q f p Z₀).r₀,
    le_rfl, h⟩

end ChebyshevIVP
