import RadiiPolynomial.Algebra.Polynomial.CompPoly.Finite
import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Operators.FiniteBlock
import RadiiPolynomial.Applications.Fourier.Head
import RadiiPolynomial.Applications.Fourier.IkData

/-!
# The linear part of a rational Fourier leaf on `ℓ²`

A certificate of a semilinear Fourier equation at a finite candidate `ā` supported in the head
`headF N = Icc (−N) N` has, whatever the degree of its nonlinearity, the same linear part: the
derivative at `ā` acts through a finitely supported symbol `β` (`β = 2ā` for the square), and the
bounds `Z₀` (the head block `P − M K_H`, `K_H = Λ_H − P L_β P`) and the head part `H` of `Z₁` (the
composed leakage kernel of `M P L_β Q`) are functions of `β`, its band `headF B` and the head
matrix `M` alone. This module states that linear part once, on the carrier
`X = WeightedLp ℤ (WeightedScalar ℂ m) 2` of a positive weight `m : ℤ → ℝ`:

* **the exact mirror** (computable): complex arithmetic on `ℚ × ℚ`, folds over `List.range` plus a
  shift and the index lists `idx N`, `leakColsQ N B`,
  `leakRowsQ N B`; the pair encoding of the Gaussian rationals `GaussianRat` (`toG`, `ofG`) and
  the coefficient `pairCoeff F n` of exact finite data `F : FinCoeff M GaussianRat` in that
  encoding, through which a leaf reads the values of the exact finite evaluator `evalFin`;
* **the bridges** from the mirror to the complex objects (`toC`, the modulus majorant `reim`, the
  folds against `Finset` sums (`toC_sum`, `sum_eq_list`, `sum_le_qsum`), the index lists against
  `headF`, `leakCols`, `leakRows`), and from
  the pair encoding to the Gaussian rationals: `toG` carries `cadd`, `csub`, `cmul`, `cscale`,
  `csum` to the ring operations, and the embedding `GaussianRat.toComplex` to `toC`
  (`toComplex_toG`, `toC_ofG`); the coefficient `toC (pairCoeff a n)` is the sum over the atoms
  of `a` (`toC_pairCoeff_eq_sum`);
* **the head record** `HeadFourierLeafQ`: the head size `N`, the band `B` of the symbol, the weight
  mirror `wQ`, the symbol mirror `muQ` of the linear part, the candidate and the head matrix as
  numerator pairs over `D`, the constants `Z0c`, `Z1c`, `RzC`, `CzC`, `RmC`, `CmC`, the squared
  tail factor `tailInvSqQ` and the row and column chunks. Its mirror maps `DFQ s`, `EQ s`, `KMQ s`,
  the normalized row and column sums and the symbol-norm majorant `betaQ s` take a mirror
  `s : ℤ → ℚ × ℚ` of the raw coefficients of `β`; its two decidable obligations are `ChecksZ s`
  and `ChunkChecksZ s`;
* **the soundness lemmas** at every symbol `β : lpOneAlg ℤ (WeightedScalar ℂ m)` with
  `rawSymbol β l = toC (s l)`: the coefficients of the candidate and of the head matrix, the band
  of `β`, the composed leakage kernel (for `B ≤ N`, a restriction of the producer of the boundary
  rows), the symbol norm `‖β‖ ≤ betaQ s`, the matrix of `P − M K_H`, the `Z₀` bound `Z0_le`, the
  head bound `H_le` and the squared `Z₁` inequality `Z1_sq_le`.

A leaf of a given degree contains this record, supplies its symbol mirror `s` with the identity
`rawSymbol β = toC ∘ s` and the support of `s` in the band, and adds its own `Y₀` and `Z₂` data.
-/

open scoped ENNReal NNReal

namespace RadiiPolynomial.Certification.Fourier

/-! ### A. The exact rational mirror -/

section Mirror

/-- Complex addition on `ℚ × ℚ` (real part, imaginary part). -/
def cadd (x y : ℚ × ℚ) : ℚ × ℚ := (x.1 + y.1, x.2 + y.2)

/-- Complex subtraction on `ℚ × ℚ`. -/
def csub (x y : ℚ × ℚ) : ℚ × ℚ := (x.1 - y.1, x.2 - y.2)

/-- Complex multiplication on `ℚ × ℚ`. -/
def cmul (x y : ℚ × ℚ) : ℚ × ℚ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Real scaling on `ℚ × ℚ`. -/
def cscale (t : ℚ) (x : ℚ × ℚ) : ℚ × ℚ := (t * x.1, t * x.2)

/-- Complex conjugation on `ℚ × ℚ`. -/
def cconj (x : ℚ × ℚ) : ℚ × ℚ := (x.1, -x.2)

/-- The squared modulus `re² + im²` (EXACT). -/
def cnormSq (x : ℚ × ℚ) : ℚ := x.1 * x.1 + x.2 * x.2

/-- Complex inversion on `ℚ × ℚ` (`0⁻¹ = 0`). -/
def cinv (x : ℚ × ℚ) : ℚ × ℚ := (x.1 / cnormSq x, -x.2 / cnormSq x)

/-- The absolute value on `ℚ`, by one comparison. -/
def qabs (q : ℚ) : ℚ := if q < 0 then -q else q

/-- The rational modulus majorant `|re| + |im|` (UPPER for the modulus). -/
def reim (x : ℚ × ℚ) : ℚ := qabs x.1 + qabs x.2

/-- The complex sum of a family over a list of modes. -/
def csum (l : List ℤ) (f : ℤ → ℚ × ℚ) : ℚ × ℚ := l.foldr (fun k acc => cadd (f k) acc) (0, 0)

/-- The rational sum of a family over a list of modes. -/
def qsum (l : List ℤ) (f : ℤ → ℚ) : ℚ := l.foldr (fun k acc => f k + acc) 0

/-- A numerator pair over `D` as a rational complex number. -/
def ofNum (D : ℤ) (p : ℤ × ℤ) : ℚ × ℚ := ((p.1 : ℚ) / D, (p.2 : ℚ) / D)

/-- The head indices `−N, …, N` (range plus shift). -/
def idx (N : ℕ) : List ℤ := (List.range (2 * N + 1)).map fun (j : ℕ) => (j : ℤ) - N

/-- The band columns `leakCols (headF N) (headF B) = {N < |k| ≤ N + B}`. -/
def leakColsQ (N B : ℕ) : List ℤ :=
  ((List.range B).map fun (j : ℕ) => (j : ℤ) - (N + B)) ++
    (List.range B).map fun (j : ℕ) => (j : ℤ) + (N + 1)

/-- The boundary rows `leakRows (headF N) (headF B) = {N − B < |n| ≤ N}` (for `B ≤ N`). -/
def leakRowsQ (N B : ℕ) : List ℤ :=
  ((List.range B).map fun (j : ℕ) => (j : ℤ) - N) ++
    (List.range B).map fun (j : ℕ) => (j : ℤ) + ((N : ℤ) + 1 - B)

/-- A pair `(re, im)` as a Gaussian rational `re + im ω` (`ω² = −1`). -/
def toG (z : ℚ × ℚ) : MvPolyBridge.GaussianRat := ⟨z.1, z.2⟩

/-- A Gaussian rational as the pair `(re, im)`. -/
def ofG (z : MvPolyBridge.GaussianRat) : ℚ × ℚ := (z.re, z.im)

/-- The coefficient at `n` of exact finite data over the Gaussian rationals, as a pair. -/
def pairCoeff {M : Type*} [DecidableEq M] (F : MvPolyBridge.FinCoeff M MvPolyBridge.GaussianRat)
    (n : M) : ℚ × ℚ :=
  ofG (F.coeff n)

end Mirror

noncomputable section

open RadiiPolynomial RadiiPolynomial.WeightedLp RadiiPolynomial.WeightedLp.Bilateral
  RadiiPolynomial.Fourier.IkData
open RadiiPolynomial.Fourier (headOfRaw coeff_headOfRaw)

/-! ### B. Bridges from the mirror to the complex objects -/

section Bridges

/-- A rational complex pair as a complex number: `toC z = z.1 + z.2 i`. -/
def toC (z : ℚ × ℚ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

@[simp] theorem toC_re (z : ℚ × ℚ) : (toC z).re = z.1 := by simp [toC]

@[simp] theorem toC_im (z : ℚ × ℚ) : (toC z).im = z.2 := by simp [toC]

theorem toC_zero : toC (0, 0) = 0 := Complex.ext (by simp) (by simp)

theorem toC_cadd (x y : ℚ × ℚ) : toC (cadd x y) = toC x + toC y :=
  Complex.ext (by simp [cadd]) (by simp [cadd])

theorem toC_csub (x y : ℚ × ℚ) : toC (csub x y) = toC x - toC y :=
  Complex.ext (by simp [csub]) (by simp [csub])

theorem toC_cmul (x y : ℚ × ℚ) : toC (cmul x y) = toC x * toC y :=
  Complex.ext (by simp [cmul]) (by simp [cmul])

theorem toC_cscale (t : ℚ) (x : ℚ × ℚ) : toC (cscale t x) = (t : ℂ) * toC x :=
  Complex.ext (by simp [cscale]) (by simp [cscale])

theorem toC_cinv (x : ℚ × ℚ) : toC (cinv x) = (toC x)⁻¹ :=
  Complex.ext (by simp [cinv, cnormSq, Complex.inv_re, Complex.normSq_apply])
    (by simp [cinv, cnormSq, Complex.inv_im, Complex.normSq_apply, neg_div])

theorem toC_cconj (x : ℚ × ℚ) : toC (cconj x) = starRingEnd ℂ (toC x) :=
  Complex.ext (by simp [cconj]) (by simp [cconj])

/-! #### The pair encoding and the Gaussian rationals -/

section Gaussian

open MvPolyBridge

theorem ofG_toG (z : ℚ × ℚ) : ofG (toG z) = z := rfl

theorem toG_ofG (z : GaussianRat) : toG (ofG z) = z := rfl

theorem toG_zero : toG (0, 0) = 0 := rfl

theorem ofG_zero : ofG 0 = (0, 0) := rfl

theorem toG_cadd (x y : ℚ × ℚ) : toG (cadd x y) = toG x + toG y := rfl

theorem toG_csub (x y : ℚ × ℚ) : toG (csub x y) = toG x - toG y := rfl

/-- The complex product on pairs is the product of the Gaussian rationals. -/
theorem toG_cmul (x y : ℚ × ℚ) : toG (cmul x y) = toG x * toG y :=
  QuadraticAlgebra.ext (by rw [GaussianRat.re_mul]; rfl) (by rw [GaussianRat.im_mul]; rfl)

theorem toG_cscale (t : ℚ) (x : ℚ × ℚ) : toG (cscale t x) = t • toG x := rfl

theorem toG_csum (l : List ℤ) (f : ℤ → ℚ × ℚ) :
    toG (csum l f) = (l.map fun k => toG (f k)).sum := by
  induction l with
  | nil => exact toG_zero
  | cons k l ih =>
    show toG (cadd (f k) (csum l f)) = _
    rw [toG_cadd, ih, List.map_cons, List.sum_cons]

/-- The embedding of the Gaussian rationals into `ℂ` is the cast `toC` of the pair encoding. -/
theorem toComplex_toG (z : ℚ × ℚ) : GaussianRat.toComplex (toG z) = toC z := by
  rw [GaussianRat.toComplex_apply]
  rfl

theorem toC_ofG (z : GaussianRat) : toC (ofG z) = GaussianRat.toComplex z :=
  (GaussianRat.toComplex_apply z).symm

/-- **The coefficient of finite data as a sum over its atoms**: `toC (pairCoeff a n)` is the sum
over the atoms `(m, z)` of `a` of `toComplex z` if `n = m` and `0` otherwise. An index may occur
several times; its coefficients add. An atom list `l.map g` is read through `List.map_map`. -/
theorem toC_pairCoeff_eq_sum {M : Type*} [DecidableEq M] (a : FinCoeff M GaussianRat) (n : M) :
    toC (pairCoeff a n) =
      (a.atoms.map fun p => if n = p.1 then GaussianRat.toComplex p.2 else 0).sum := by
  rw [pairCoeff, toC_ofG, FinCoeff.coeff]
  induction a.atoms with
  | nil => exact map_zero _
  | cons p l ih =>
    rw [List.foldr_cons, List.map_cons, List.sum_cons, ← ih]
    by_cases h : n = p.1
    · rw [ite_eq_left h.symm, ite_eq_left h, map_add]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_add]

/-- **Finite data without atoms** (`0` by `FinCoeff.atoms_zero`, or `⟨[]⟩`) has the coefficient
`0` at every index. -/
@[simp] theorem toC_pairCoeff_nil {M : Type*} [DecidableEq M] {a : FinCoeff M GaussianRat}
    (h : a.atoms = []) (n : M) : toC (pairCoeff a n) = 0 := by
  rw [toC_pairCoeff_eq_sum, h, List.map_nil, List.sum_nil]

/-- **The coefficient of a literal atom list**: the first atom `(m, z)` contributes
`Re z + Im z i` at the index `m`, added to the coefficient of the remaining atoms. -/
@[simp] theorem toC_pairCoeff_cons {M : Type*} [DecidableEq M] (p : M × GaussianRat)
    (l : List (M × GaussianRat)) (n : M) :
    toC (pairCoeff ⟨p :: l⟩ n) =
      (if n = p.1 then (p.2.re : ℂ) + (p.2.im : ℂ) * Complex.I else 0) +
        toC (pairCoeff ⟨l⟩ n) := by
  rw [toC_pairCoeff_eq_sum, toC_pairCoeff_eq_sum, List.map_cons, List.sum_cons,
    GaussianRat.toComplex_apply]

end Gaussian

theorem qabs_eq (q : ℚ) : qabs q = |q| := by
  unfold qabs
  split_ifs with h
  · exact (abs_of_neg h).symm
  · exact (abs_of_nonneg (not_lt.1 h)).symm

/-- **The rational modulus majorant** `‖z‖ ≤ |Re z| + |Im z|` (UPPER). -/
theorem norm_le_reim (z : ℚ × ℚ) : ‖toC z‖ ≤ (reim z : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
  rw [toC_re, toC_im, reim, Rat.cast_add, qabs_eq, qabs_eq, Rat.cast_abs, Rat.cast_abs]

/-- **The exact squared modulus** `‖z‖² = re² + im²`. -/
theorem sq_norm_toC (z : ℚ × ℚ) : ‖toC z‖ ^ 2 = (cnormSq z : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply, toC_re, toC_im, cnormSq]
  push_cast
  ring

/-- The normalized entry against its rational majorant, at a positive weight `m = w`. -/
theorem weighted_le_reim {m : ℤ → ℝ} [PosWeight m] {w : ℤ → ℚ} (hw : ∀ n, m n = w n)
    (z : ℚ × ℚ) (i j : ℤ) : ‖toC z‖ * m i / m j ≤ ((reim z * w i / w j : ℚ) : ℝ) := by
  rw [Rat.cast_div, Rat.cast_mul, ← hw, ← hw]
  gcongr
  all_goals first | exact norm_le_reim z | exact (PosWeight.weight_pos _).le

/-! #### Folds over lists versus `Finset` sums -/

theorem toC_csum (l : List ℤ) (f : ℤ → ℚ × ℚ) :
    toC (csum l f) = (l.map fun k => toC (f k)).sum := by
  induction l with
  | nil => exact toC_zero
  | cons k l ih =>
    show toC (cadd (f k) (csum l f)) = _
    rw [toC_cadd, ih, List.map_cons, List.sum_cons]

/-- `toC` carries finite sums of pairs to finite sums. -/
theorem toC_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ × ℚ) :
    toC (∑ i ∈ s, f i) = ∑ i ∈ s, toC (f i) :=
  map_sum (⟨⟨toC, toC_zero⟩, fun x y => toC_cadd x y⟩ : ℚ × ℚ →+ ℂ) f s

/-- The fold `qsum` is the list sum (a `foldr` identity). -/
theorem qsum_eq_sum (l : List ℤ) (f : ℤ → ℚ) : qsum l f = (l.map f).sum := by
  rw [qsum, List.sum_eq_foldr, List.foldr_map]

theorem cast_qsum (l : List ℤ) (f : ℤ → ℚ) :
    ((qsum l f : ℚ) : ℝ) = (l.map fun k => (f k : ℝ)).sum := by
  rw [qsum_eq_sum, Rat.cast_list_sum, List.map_map]
  rfl

theorem qsum_append (l₁ l₂ : List ℤ) (f : ℤ → ℚ) :
    qsum (l₁ ++ l₂) f = qsum l₁ f + qsum l₂ f := by
  rw [qsum_eq_sum, qsum_eq_sum, qsum_eq_sum, List.map_append, List.sum_append]

/-- The fold over the concatenation of chunks is the sum of the chunk folds. -/
theorem qsum_flatten (ls : List (List ℤ)) (f : ℤ → ℚ) :
    qsum ls.flatten f = (ls.map fun l => qsum l f).sum := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [List.flatten_cons, qsum_append, ih, List.map_cons, List.sum_cons]

/-- A `Finset` sum over `s` is the list sum over a duplicate-free list with the same members. -/
theorem sum_eq_list {R : Type*} [AddCommMonoid R] {s : Finset ℤ} {l : List ℤ} (hl : l.Nodup)
    (hs : ∀ n, n ∈ s ↔ n ∈ l) (f : ℤ → R) : ∑ n ∈ s, f n = (l.map f).sum := by
  rw [show s = l.toFinset from Finset.ext fun n => by rw [hs, List.mem_toFinset],
    List.sum_toFinset _ hl]

/-- **A finite sum of real terms, each at most a rational term, is at most the fold `qsum`** over
a duplicate-free list with the same members. -/
theorem sum_le_qsum {s : Finset ℤ} {l : List ℤ} (hl : l.Nodup)
    (hs : ∀ n, n ∈ s ↔ n ∈ l) {f : ℤ → ℝ} {g : ℤ → ℚ} (h : ∀ n ∈ s, f n ≤ g n) :
    ∑ n ∈ s, f n ≤ (qsum l g : ℝ) := by
  rw [cast_qsum, ← sum_eq_list hl hs]
  exact Finset.sum_le_sum h

/-! #### The index lists -/

theorem mem_idx {N : ℕ} {k : ℤ} : k ∈ idx N ↔ -(N : ℤ) ≤ k ∧ k ≤ N := by
  simp only [idx, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨(k + N).toNat, by omega, by omega⟩

theorem mem_leakColsQ {N B : ℕ} {k : ℤ} :
    k ∈ leakColsQ N B ↔
      (-((N : ℤ) + B) ≤ k ∧ k ≤ -((N : ℤ) + 1)) ∨ ((N : ℤ) + 1 ≤ k ∧ k ≤ N + B) := by
  simp only [leakColsQ, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
  · rintro (h | h)
    · exact Or.inl ⟨(k + (N + B)).toNat, by omega, by omega⟩
    · exact Or.inr ⟨(k - (N + 1)).toNat, by omega, by omega⟩

theorem mem_leakRowsQ {N B : ℕ} {k : ℤ} :
    k ∈ leakRowsQ N B ↔
      (-(N : ℤ) ≤ k ∧ k ≤ -(N : ℤ) + B - 1) ∨ ((N : ℤ) + 1 - B ≤ k ∧ k ≤ N) := by
  simp only [leakRowsQ, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
  · rintro (h | h)
    · exact Or.inl ⟨(k + N).toNat, by omega, by omega⟩
    · exact Or.inr ⟨(k - ((N : ℤ) + 1 - B)).toNat, by omega, by omega⟩

theorem nodup_idx (N : ℕ) : (idx N).Nodup :=
  (List.nodup_range).map fun a b h => by omega

theorem nodup_leakColsQ (N B : ℕ) : (leakColsQ N B).Nodup := by
  refine List.nodup_append.2 ⟨(List.nodup_range).map fun a b h => by omega,
    (List.nodup_range).map fun a b h => by omega, ?_⟩
  simp only [List.mem_map, List.mem_range]
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  omega

theorem nodup_leakRowsQ {N B : ℕ} (hB : B ≤ N) : (leakRowsQ N B).Nodup := by
  refine List.nodup_append.2 ⟨(List.nodup_range).map fun a b h => by omega,
    (List.nodup_range).map fun a b h => by omega, ?_⟩
  simp only [List.mem_map, List.mem_range]
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  omega

/-- **The index bridge** `∑_{k ∈ headF N} f k = ∑_{j < 2N+1} f (j − N)` (as the list `idx N`). -/
theorem sum_headF_eq_list {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℤ → R) :
    ∑ k ∈ headF N, f k = ((idx N).map f).sum :=
  sum_eq_list (nodup_idx N) (fun _ => by rw [Finset.mem_Icc, mem_idx]) f

/-- The band columns of the head `|n| ≤ N` and the band `|b| ≤ B`: `N < |k| ≤ N + B`. -/
theorem mem_leakCols_iff (N B : ℕ) (k : ℤ) :
    k ∈ leakCols (headF N) (headF B) ↔ k ∈ leakColsQ N B := by
  simp only [mem_leakCols, mem_leakColsQ, Finset.mem_Icc]
  constructor
  · rintro ⟨hk, n, hn, hb⟩
    omega
  · intro h
    refine ⟨by omega, ?_⟩
    rcases h with h | h
    · exact ⟨-(N : ℤ), by omega, by omega⟩
    · exact ⟨(N : ℤ), by omega, by omega⟩

/-- The boundary rows of the head `|n| ≤ N` and the band `|b| ≤ B ≤ N`: `N − B < |n| ≤ N`. -/
theorem mem_leakRows_iff {N B : ℕ} (hB : B ≤ N) (n : ℤ) :
    n ∈ leakRows (headF N) (headF B) ↔ n ∈ leakRowsQ N B := by
  simp only [leakRows, Finset.mem_filter, mem_leakRowsQ, Finset.mem_Icc]
  constructor
  · rintro ⟨hn, b, hb, hnb⟩
    omega
  · intro h
    refine ⟨by omega, ?_⟩
    rcases h with h | h
    · exact ⟨(B : ℤ), by omega, by omega⟩
    · exact ⟨-(B : ℤ), by omega, by omega⟩

theorem leakCols_eq (N B : ℕ) : leakCols (headF N) (headF B) = (leakColsQ N B).toFinset :=
  Finset.ext fun k => by rw [List.mem_toFinset]; exact mem_leakCols_iff N B k

theorem leakRows_eq {N B : ℕ} (hB : B ≤ N) :
    leakRows (headF N) (headF B) = (leakRowsQ N B).toFinset :=
  Finset.ext fun n => by rw [List.mem_toFinset]; exact mem_leakRows_iff hB n

/-- Chunk coverage for folds: the fold over the covered list is at most the sum of the chunk
bounds. -/
theorem qsum_le_of_parts {ps : List (List ℤ × ℚ)} {l : List ℤ} (h : l = (ps.map Prod.fst).flatten)
    {f : ℤ → ℚ} (hp : ∀ p ∈ ps, qsum p.1 f ≤ p.2) : qsum l f ≤ (ps.map Prod.snd).sum := by
  rw [h, qsum_flatten, List.map_map]
  exact List.sum_le_sum hp

end Bridges

end

/-! ### C. The head record and its obligations -/

section Leaf

/-- **The head record of a rational Fourier leaf** on the head `|n| ≤ N` with the band `|b| ≤ B`
of the symbol `β` of the linear part: the weight `wQ`, the symbol mirror `muQ`, the candidate and
the head matrix as numerator pairs over `D`, the `Z₀` and `Z₁` constants of record with the four
bounds of the normalized row and column sums, the square of the tail factor and the row chunks of
the head and the column chunks of the band columns. The chunks are an engineering choice;
`ChecksZ` verifies that they cover the index lists. -/
structure HeadFourierLeafQ where
  /-- The head is `|n| ≤ N`. -/
  N : ℕ
  /-- The band of the symbol `β` is `|b| ≤ B`. -/
  B : ℕ
  /-- The rational weight `n ↦ wQ n` (the mirror of the weight of the carrier). -/
  wQ : ℤ → ℚ
  /-- The symbol mirror. -/
  muQ : ℤ → ℚ × ℚ
  /-- The common denominator of the data. -/
  D : ℤ
  /-- The candidate `ā_n`, `n = −N, …, N`, as numerator pairs over `D`. -/
  abarNum : List (ℤ × ℤ)
  /-- The head matrix, rows and columns `−N, …, N`, as numerator pairs over `D`. -/
  MNum : List (List (ℤ × ℤ))
  /-- The `Z₀` constant of record. -/
  Z0c : ℚ
  /-- The `Z₁` constant of record. -/
  Z1c : ℚ
  /-- The upper bound of the normalized `Z₀` row sums. -/
  RzC : ℚ
  /-- The upper bound of the normalized `Z₀` column sums. -/
  CzC : ℚ
  /-- The upper bound of the composed-kernel row sums. -/
  RmC : ℚ
  /-- The upper bound of the composed-kernel column sums. -/
  CmC : ℚ
  /-- An upper bound of the squared tail factor `‖tailSymbol‖_∞²`. -/
  tailInvSqQ : ℚ
  /-- The row chunks of `idx N` of the `Z₀` and composed-kernel checks. -/
  rowChunks : List (List ℤ)
  /-- The column chunks of `leakColsQ N B` of the composed-kernel checks. -/
  colChunks : List (List ℤ)

namespace HeadFourierLeafQ

variable (L : HeadFourierLeafQ)

/-- **The centre accessor** `ā_n` (`0` off `−N, …, N`). -/
def abarQ (n : ℤ) : ℚ × ℚ :=
  if -(L.N : ℤ) ≤ n ∧ n ≤ L.N then ofNum L.D (L.abarNum.getD (n + L.N).toNat (0, 0)) else (0, 0)

/-- **The matrix accessor** `M_ij` (`0` off the head block). -/
def MQ (i j : ℤ) : ℚ × ℚ :=
  if (-(L.N : ℤ) ≤ i ∧ i ≤ L.N) ∧ (-(L.N : ℤ) ≤ j ∧ j ≤ L.N) then
    ofNum L.D ((L.MNum.getD (i + L.N).toNat []).getD (j + L.N).toNat (0, 0))
  else (0, 0)

variable (s : ℤ → ℚ × ℚ)

/-- The finite Jacobian `DF_{nj} = μ_n δ_{nj} − s_{n−j}` at the symbol mirror `s`. -/
def DFQ (n j : ℤ) : ℚ × ℚ :=
  csub (if n = j then L.muQ n else (0, 0)) (s (n - j))

/-- The `Z₀` defect matrix `E = I − M DF` on the head. -/
def EQ (i j : ℤ) : ℚ × ℚ :=
  csub (if i = j then (1, 0) else (0, 0)) (csum (idx L.N) fun n => cmul (L.MQ i n) (L.DFQ s n j))

/-- The COMPOSED leakage kernel `K_M(i,k) = ∑_{n ∈ leakRows} M_in · s_{n−k}`. -/
def KMQ (i k : ℤ) : ℚ × ℚ :=
  csum (leakRowsQ L.N L.B) fun n => cmul (L.MQ i n) (s (n - k))

/-- The normalized `Z₀` row sum `∑_j (|Re| + |Im|)(E_ij) w_i / w_j` (UPPER for the moduli). -/
def z0RowQ (i : ℤ) : ℚ :=
  qsum (idx L.N) fun j => reim (L.EQ s i j) * L.wQ i / L.wQ j

/-- The normalized `Z₀` column sum. -/
def z0ColQ (j : ℤ) : ℚ :=
  qsum (idx L.N) fun i => reim (L.EQ s i j) * L.wQ i / L.wQ j

/-- The normalized composed-kernel row sum over the band columns. -/
def kmRowQ (i : ℤ) : ℚ :=
  qsum (leakColsQ L.N L.B) fun k => reim (L.KMQ s i k) * L.wQ i / L.wQ k

/-- The normalized composed-kernel column sum over the head rows. -/
def kmColQ (k : ℤ) : ℚ :=
  qsum (idx L.N) fun i => reim (L.KMQ s i k) * L.wQ i / L.wQ k

/-- The symbol-norm majorant `∑_{|k| ≤ N} (|Re| + |Im|)(s_k) w_k` of `‖β‖` (UPPER). -/
def betaQ : ℚ := qsum (idx L.N) fun k => reim (s k) * L.wQ k

/-- **The obligations of the linear part** at the symbol mirror `s` (ONE conjunction, decidable):
the band fits the head, the chunks cover the head rows and the band columns, the `Z₀` and `Z₁`
combinations of record hold, and the constants are nonnegative. -/
abbrev ChecksZ : Prop :=
  L.B ≤ L.N ∧
  idx L.N = L.rowChunks.flatten ∧
  leakColsQ L.N L.B = L.colChunks.flatten ∧
  L.RzC * L.CzC ≤ L.Z0c ^ 2 ∧
  L.RmC * L.CmC + L.betaQ s ^ 2 * L.tailInvSqQ ≤ L.Z1c ^ 2 ∧
  0 ≤ L.Z0c ∧ 0 ≤ L.Z1c ∧ 0 ≤ L.RzC ∧ 0 ≤ L.CzC ∧ 0 ≤ L.RmC ∧ 0 ≤ L.CmC

/-- **The per-chunk obligations of the linear part** at the symbol mirror `s`: the normalized rows
and columns of every chunk are at most `RzC`, `CzC`, `RmC`, `CmC`. -/
abbrev ChunkChecksZ : Prop :=
  (∀ c ∈ L.rowChunks, ∀ i ∈ c, L.z0RowQ s i ≤ L.RzC) ∧
  (∀ c ∈ L.rowChunks, ∀ j ∈ c, L.z0ColQ s j ≤ L.CzC) ∧
  (∀ c ∈ L.rowChunks, ∀ i ∈ c, L.kmRowQ s i ≤ L.RmC) ∧
  (∀ c ∈ L.colChunks, ∀ k ∈ c, L.kmColQ s k ≤ L.CmC)

end HeadFourierLeafQ

end Leaf

noncomputable section

open RadiiPolynomial RadiiPolynomial.WeightedLp RadiiPolynomial.WeightedLp.Bilateral
  RadiiPolynomial.Fourier.IkData
open RadiiPolynomial.Fourier (headOfRaw coeff_headOfRaw)

/-- The carrier `ℓ²_m(ℤ; ℂ)` of a weight `m`. -/
local notation "X[" m "]" => WeightedLp ℤ (WeightedScalar ℂ m) 2

/-! ### D. The head record as complex objects -/

namespace HeadFourierLeafQ

variable (L : HeadFourierLeafQ)

section Objects

variable (m : ℤ → ℝ) [PosWeight m]

/-- **The candidate** `ā = J_F (ā_n)` on the head `|n| ≤ N`. -/
def abar : X[m] := headOfRaw (headF L.N) fun n => toC (L.abarQ n)

theorem abar_supp : ∀ k ∉ headF L.N, coeff (L.abar m) k = 0 := fun k hk => by
  rw [abar, coeff_headOfRaw, ite_eq_right hk]

/-- **The head matrix** as a bounded operator (a finite matrix on `headF N`). -/
def Mop : X[m] →L[ℂ] X[m] :=
  finMatrixCLM (E := WeightedScalar ℂ m) (p := 2) (headF L.N) fun i j => toC (L.MQ i j)

/-- `P M = M` by construction (no computation). -/
theorem hPM :
    headProj (𝕜 := ℂ) (E := WeightedScalar ℂ m) (p := 2) (headF L.N) ∘L L.Mop m = L.Mop m :=
  headProj_comp_finMatrixCLM _ _

end Objects

section Data

variable {m : ℤ → ℝ} [PosWeight m]

theorem abarQ_eq_zero {n : ℤ} (hn : n ∉ headF L.N) : L.abarQ n = (0, 0) := by
  rw [abarQ, ite_eq_right fun h => hn (Finset.mem_Icc.2 h)]

theorem coeff_abar (n : ℤ) : coeff (L.abar m) n = toC (L.abarQ n) := by
  rw [abar, coeff_headOfRaw]
  split_ifs with h
  · rfl
  · rw [L.abarQ_eq_zero h, toC_zero]

/-- **A conjugate-symmetric mirror gives a conjugate-symmetric candidate**: if
`ā₋ₙ = conj āₙ` holds for the mirror on `idx N`, then `coeff ā (-n) = conj (coeff ā n)` at every
`n`, for every weight `m`. -/
theorem coeff_abar_neg (hsym : ∀ n ∈ idx L.N, L.abarQ (-n) = cconj (L.abarQ n)) (n : ℤ) :
    coeff (L.abar m) (-n) = starRingEnd ℂ (coeff (L.abar m) n) := by
  rw [L.coeff_abar, L.coeff_abar, ← toC_cconj]
  by_cases h : n ∈ headF L.N
  · rw [hsym n (mem_idx.2 (Finset.mem_Icc.1 h))]
  · rw [L.abarQ_eq_zero h, L.abarQ_eq_zero ((neg_mem_headF L.N n).not.2 h)]
    simp [cconj]

theorem MQ_eq_zero {i j : ℤ} (h : ¬(i ∈ headF L.N ∧ j ∈ headF L.N)) : L.MQ i j = (0, 0) := by
  rw [MQ, ite_eq_right fun h' => h ⟨Finset.mem_Icc.2 h'.1, Finset.mem_Icc.2 h'.2⟩]

/-- **The matrix of `M`** is the mirror (every `i`, `j`; `0` off the head block on both sides). -/
theorem matrixOf_Mop (i j : ℤ) : matrixOf (L.Mop m) i j = toC (L.MQ i j) := by
  rw [Mop, matrixOf_finMatrixCLM]
  split_ifs with h
  · rfl
  · rw [L.MQ_eq_zero h, toC_zero]

/-- **The band of `β`**: `rawSymbol β l = 0` for `|l| > B` when the raw coefficients of `β` are
`toC ∘ s` and `s` vanishes off the band. -/
theorem band_beta {β : lpOneAlg ℤ (WeightedScalar ℂ m)} {s : ℤ → ℚ × ℚ}
    (hβ : ∀ l, rawSymbol β l = toC (s l)) (hs : ∀ l ∉ headF L.B, s l = (0, 0)) :
    ∀ l ∉ headF L.B, rawSymbol β l = 0 := fun l hl => by
  rw [hβ, hs l hl, toC_zero]

/-- **The composed leakage kernel** of `β` is the mirror `K_M` of `s` (every `i`, `k`; `B ≤ N`). -/
theorem composedLeakKernel_eq (hB : L.B ≤ L.N) {β : lpOneAlg ℤ (WeightedScalar ℂ m)}
    {s : ℤ → ℚ × ℚ} (hβ : ∀ l, rawSymbol β l = toC (s l)) (i k : ℤ) :
    composedLeakKernel (L.Mop m) β (headF L.N) (headF L.B) i k = toC (L.KMQ s i k) := by
  rw [composedLeakKernel, KMQ, toC_csum, leakRows_eq hB, List.sum_toFinset _ (nodup_leakRowsQ hB)]
  exact congrArg List.sum (List.map_congr_left fun n _ => by
    rw [L.matrixOf_Mop, toC_cmul, hβ])

/-- **The symbol norm** `‖β‖ = ∑ ‖s_k‖ m_k ≤ betaQ s` (UPPER through `|Re| + |Im|`), when the raw
coefficients of `β` are `toC ∘ s` and `s` vanishes off the head. -/
theorem norm_beta_le (hw : ∀ n, m n = (L.wQ n : ℝ)) {β : lpOneAlg ℤ (WeightedScalar ℂ m)}
    {s : ℤ → ℚ × ℚ} (hβ : ∀ l, rawSymbol β l = toC (s l))
    (hsN : ∀ l ∉ headF L.N, s l = (0, 0)) : ‖β‖ ≤ (L.betaQ s : ℝ) := by
  rw [norm_symbol_eq, tsum_eq_sum (s := headF L.N) fun l hl => by
      rw [hβ, hsN l hl, toC_zero, norm_zero, zero_mul],
    betaQ, cast_qsum, ← sum_headF_eq_list]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [hβ, Rat.cast_mul, ← hw]
  exact mul_le_mul_of_nonneg_right (norm_le_reim _) (PosWeight.weight_pos _).le

variable (hm : Moderate m m 1)

/-- The Jacobian block `K_H` of `β` has the mirror matrix `DF` of `s` on the head block. -/
theorem matrixOf_Kh {μ : ℤ → ℂ} (hμ : ∀ n, μ n = toC (L.muQ n))
    {β : lpOneAlg ℤ (WeightedScalar ℂ m)} {s : ℤ → ℚ × ℚ} (hβ : ∀ l, rawSymbol β l = toC (s l))
    {n j : ℤ} (hn : n ∈ headF L.N) (hj : j ∈ headF L.N) :
    matrixOf (headBlock (headF L.N) μ
      (symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm) β)) n j = toC (L.DFQ s n j) := by
  rw [headBlock, matrixOf_sub, headDiag, matrixOf_diagCLM, matrixOf_headProj_symbolAction_headProj,
    ite_eq_left (show n ∈ headF L.N ∧ j ∈ headF L.N from ⟨hn, hj⟩), DFQ, toC_csub, hβ]
  simp only [Set.indicator_apply, Finset.mem_coe]
  by_cases h : n = j
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left hn, hμ]
  · rw [ite_eq_right h, ite_eq_right h, toC_zero]

/-- **The `Z₀` matrix** `P − M K_H` of `β` on the head block is the mirror `E = I − M DF` of `s`. -/
theorem matrixOf_Z0op_eq {μ : ℤ → ℂ} (hμ : ∀ n, μ n = toC (L.muQ n))
    {β : lpOneAlg ℤ (WeightedScalar ℂ m)} {s : ℤ → ℚ × ℚ} (hβ : ∀ l, rawSymbol β l = toC (s l))
    (i j : ℤ) (hi : i ∈ headF L.N) (hj : j ∈ headF L.N) :
    matrixOf (headProj (headF L.N) - L.Mop m ∘L headBlock (headF L.N) μ
      (symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm) β)) i j = toC (L.EQ s i j) := by
  have h₂ : ∀ x, ∀ n ∉ headF L.N,
      coeff (headBlock (headF L.N) μ
        (symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm) β) x) n = 0 :=
    fun x n hn => by
      rw [← headProj_comp_headBlock (headF L.N) μ (symbolAction₀ (p := 2)
          (Moderate.weightedScalar_iff.mpr hm) β), ContinuousLinearMap.comp_apply, coeff_headProj,
        ite_eq_right hn]
  rw [matrixOf_sub, matrixOf_headProj, matrixOf_comp_of_support (L.Mop m) _ h₂, EQ, toC_csub,
    toC_csum, ← sum_headF_eq_list]
  congr 1
  · by_cases h : i = j
    · rw [ite_eq_left ⟨h, hi⟩, ite_eq_left h]
      exact Complex.ext (by simp) (by simp)
    · rw [ite_eq_right fun h' => h h'.1, ite_eq_right h, toC_zero]
  · exact Finset.sum_congr rfl fun n hn => by
      rw [L.matrixOf_Mop, L.matrixOf_Kh hm hμ hβ hn hj, toC_cmul]

end Data

/-! ### E. The bounds of the linear part -/

section Bounds

variable {m : ℤ → ℝ} [PosWeight m] (hm : Moderate m m 1)

/-- **The `Z₀` bound** `‖P − M K_H‖ ≤ Z0c` at the symbol `β` with raw coefficients `toC ∘ s`, under
the obligations of the linear part at `s` and the bridges `m = wQ`, `μ = toC ∘ muQ`. -/
theorem Z0_le {s : ℤ → ℚ × ℚ} (hL : L.ChecksZ s) (hC : L.ChunkChecksZ s)
    (hw : ∀ n, m n = (L.wQ n : ℝ)) {μ : ℤ → ℂ} (hμ : ∀ n, μ n = toC (L.muQ n))
    {β : lpOneAlg ℤ (WeightedScalar ℂ m)} (hβ : ∀ l, rawSymbol β l = toC (s l)) :
    ‖headProj (headF L.N) - L.Mop m ∘L headBlock (headF L.N) μ
      (symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm) β)‖ ≤ (L.Z0c : ℝ) := by
  obtain ⟨-, hcR, -, hZ0, -, hZ0c, -, hRz, hCz, -, -⟩ := hL
  have hrow := hcR ▸ List.forall_mem_flatten.2 hC.1
  have hcol := hcR ▸ List.forall_mem_flatten.2 hC.2.1
  refine (norm_le_sqrt_of_block _ (by simpa only [id_sub_blockMap] using
      headProj_comp_id_sub_blockMap_comp_headProj (headF L.N) μ _ (L.Mop m) (L.hPM m))
    (R := (L.RzC : ℝ)) (C := (L.CzC : ℝ)) (by exact_mod_cast hRz) (by exact_mod_cast hCz) ?_
    ?_).trans ?_
  · intro i hi
    refine le_trans ?_ (show (L.z0RowQ s i : ℝ) ≤ L.RzC by
      exact_mod_cast hrow i (mem_idx.2 (Finset.mem_Icc.1 hi)))
    rw [z0RowQ, cast_qsum, ← sum_headF_eq_list]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [schurEntry, L.matrixOf_Z0op_eq hm hμ hβ i j hi hj, WeightedScalar.fiberTrivialization_weight,
      WeightedScalar.fiberTrivialization_weight]
    exact weighted_le_reim hw _ i j
  · intro j hj
    refine le_trans ?_ (show (L.z0ColQ s j : ℝ) ≤ L.CzC by
      exact_mod_cast hcol j (mem_idx.2 (Finset.mem_Icc.1 hj)))
    rw [z0ColQ, cast_qsum, ← sum_headF_eq_list]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [schurEntry, L.matrixOf_Z0op_eq hm hμ hβ i j hi hj, WeightedScalar.fiberTrivialization_weight,
      WeightedScalar.fiberTrivialization_weight]
    exact weighted_le_reim hw _ i j
  · exact (Real.sqrt_le_sqrt (show (L.RzC : ℝ) * L.CzC ≤ (L.Z0c : ℝ) ^ 2 by
      exact_mod_cast hZ0)).trans_eq (Real.sqrt_sq (by exact_mod_cast hZ0c))

/-- **The head bound of `Z₁`** `‖M P L_β Q‖ ≤ √(RmC CmC)` at the symbol `β` with raw coefficients
`toC ∘ s`, `s` supported in the band, under the obligations of the linear part at `s` and the
bridge `m = wQ`. -/
theorem H_le {s : ℤ → ℚ × ℚ} (hL : L.ChecksZ s) (hC : L.ChunkChecksZ s)
    (hw : ∀ n, m n = (L.wQ n : ℝ)) {β : lpOneAlg ℤ (WeightedScalar ℂ m)}
    (hβ : ∀ l, rawSymbol β l = toC (s l)) (hs : ∀ l ∉ headF L.B, s l = (0, 0)) :
    ‖L.Mop m ∘L headProj (headF L.N) ∘L
      symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm) β ∘L tailProj (headF L.N)‖ ≤
      √((L.RmC : ℝ) * L.CmC) := by
  obtain ⟨hB, hcR, hcC, -, -, -, -, -, -, hRm, hCm⟩ := hL
  have hrow := hcR ▸ List.forall_mem_flatten.2 hC.2.2.1
  have hcol := hcC ▸ List.forall_mem_flatten.2 hC.2.2.2
  refine norm_head_term_le_composed (Moderate.weightedScalar_iff.mpr hm) β (headF L.N) (headF L.B)
    (L.Mop m) (L.band_beta hβ hs) (L.hPM m) (by exact_mod_cast hRm) (by exact_mod_cast hCm) ?_ ?_
  · intro i hi
    refine le_trans ?_ (show (L.kmRowQ s i : ℝ) ≤ L.RmC by
      exact_mod_cast hrow i (mem_idx.2 (Finset.mem_Icc.1 hi)))
    rw [kmRowQ, cast_qsum, ← List.sum_toFinset _ (nodup_leakColsQ _ _), ← leakCols_eq]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [L.composedLeakKernel_eq hB hβ, WeightedScalar.fiberTrivialization_weight,
      WeightedScalar.fiberTrivialization_weight]
    exact weighted_le_reim hw _ i k
  · intro k hk
    refine le_trans ?_ (show (L.kmColQ s k : ℝ) ≤ L.CmC by
      exact_mod_cast hcol k ((mem_leakCols_iff _ _ k).1 hk))
    rw [kmColQ, cast_qsum, ← sum_headF_eq_list]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [L.composedLeakKernel_eq hB hβ, WeightedScalar.fiberTrivialization_weight,
      WeightedScalar.fiberTrivialization_weight]
    exact weighted_le_reim hw _ i k

/-- **The squared `Z₁` inequality** `H² + (‖β‖ / x)² ≤ Z1c²` at `H = √(RmC CmC)`, for every tail
factor `x` with `(x²)⁻¹ ≤ tailInvSqQ`, at the symbol `β` with raw coefficients `toC ∘ s`, `s`
supported in the head, under the obligations of the linear part at `s` and the bridge `m = wQ`. -/
theorem Z1_sq_le {s : ℤ → ℚ × ℚ} (hL : L.ChecksZ s) (hw : ∀ n, m n = (L.wQ n : ℝ))
    {β : lpOneAlg ℤ (WeightedScalar ℂ m)} (hβ : ∀ l, rawSymbol β l = toC (s l))
    (hsN : ∀ l ∉ headF L.N, s l = (0, 0)) :
    ∀ x : ℝ, (x ^ 2)⁻¹ ≤ (L.tailInvSqQ : ℝ) →
      √((L.RmC : ℝ) * L.CmC) ^ 2 + (‖β‖ / x) ^ 2 ≤ (L.Z1c : ℝ) ^ 2 := by
  obtain ⟨-, -, -, -, hZ1, -, -, -, -, hRm, hCm⟩ := hL
  intro x hx
  have hH : √((L.RmC : ℝ) * L.CmC) ^ 2 = (L.RmC : ℝ) * L.CmC :=
    Real.sq_sqrt (mul_nonneg (by exact_mod_cast hRm) (by exact_mod_cast hCm))
  have hβ₂ : ‖β‖ ^ 2 ≤ (L.betaQ s : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (L.norm_beta_le hw hβ hsN) 2
  have hc : ((L.RmC * L.CmC + L.betaQ s ^ 2 * L.tailInvSqQ : ℚ) : ℝ) ≤ ((L.Z1c ^ 2 : ℚ) : ℝ) :=
    Rat.cast_le.2 hZ1
  push_cast at hc
  have hβx := mul_le_mul hβ₂ hx (inv_nonneg.2 (sq_nonneg x)) (sq_nonneg _)
  rw [hH, div_pow, div_eq_mul_inv]
  linarith

end Bounds

end HeadFourierLeafQ

end

end RadiiPolynomial.Certification.Fourier
