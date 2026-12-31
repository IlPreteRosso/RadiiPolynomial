import RadiiPolynomial.Algebra.Polynomial.CompPoly.Interpretation
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Chebyshev.Coefficients
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.FiniteArray
import RadiiPolynomial.Certification.IVP.Chebyshev.Proposal

/-!
# Cached polynomial rows for Chebyshev IVPs

Every column of the derivative reads translates of the same partial derivatives at the
centre. Compute those polynomials once, together with the field values. A stored array
contains the nonnegative coefficients of an even Laurent polynomial. Its zero mode is
single. We keep the full product at every step, since a later multiplication can move
a high mode back into the head.

The cache changes how the rational coefficients are obtained. The residual, comparison
and leakage below agree with the existing checks, for arbitrary return columns.
-/

open RadiiPolynomial MvPolyBridge RadiiPolynomial.Certification.Rational

namespace ChebyshevIVP.Cached

variable {L : ℕ}

/-! ## Full rows and their meaning -/

private def row (n : ℕ) (a : ℕ → ℚ) := Array.ofFn (fun i : Fin n => a i)

private def add (a b : Array ℚ) :=
  row (max a.size b.size) fun k => a.getD k 0 + b.getD k 0

private def scale (q : ℚ) (a : Array ℚ) :=
  row a.size fun k => q * a.getD k 0

private def convolution (a b : Array ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (2 * a.size + 1),
    let j := (i : ℤ) - a.size
    b.getD ((k : ℤ) - j).natAbs 0 * a.getD j.natAbs 0

private def mul (a b : Array ℚ) :=
  if a.size = 0 ∨ b.size = 0 then #[] else row (a.size + b.size) (convolution a b)

private def ops : CompPoly.Ops (Array ℚ) where
  constant q := if q = 0 then #[] else #[q]
  add := add
  sub a b := add a (scale (-1) b)
  mul := mul
  neg := scale (-1)
  scale := scale

private theorem late (a : Array ℚ) (k : ℕ) (h : a.size ≤ k) : a.getD k 0 = 0 := by
  simp [Array.getD, not_lt.mpr h]

private theorem read_row (n : ℕ) (a : ℕ → ℚ) (k : ℕ) (h : ∀ i ≥ n, a i = 0) :
    (row n a).getD k 0 = a k := by
  by_cases hk : k < n
  · simp [row, Array.getD, hk]
  rw [late _ k (by simpa [row] using le_of_not_gt hk), h k (le_of_not_gt hk)]

section Semantics

open l1Chebyshev (toSeq)
open CompPoly (laurentModes mem_laurentModes_iff)

variable {ν : PosReal} [Fact (1 ≤ (ν : ℝ))]
private abbrev Model (w : PosReal) [Fact (1 ≤ (w : ℝ))] := ↥(l1Chebyshev.symmetricSubalgebra w)

private def Reads (a : Array ℚ) (x : Model ν) : Prop :=
  ∀ n : ℕ, toSeq x.val (n : ℤ) = (a.getD n 0 : ℝ)

variable {a b : Array ℚ} {x y : Model ν}

private theorem Reads.signed (h : Reads a x) (k : ℤ) :
    lpOneAlg.toRealSeq x.val k = (a.getD k.natAbs 0 : ℝ) := by
  change toSeq x.val k = _
  rw [← l1Chebyshev.symmetrize_eq_self_of_isSymmetric x.val x.property,
    l1Chebyshev.symmetrize_toSeq]
  exact h _

private theorem Reads.add (ha : Reads a x) (hb : Reads b y) : Reads (add a b) (x+y) := by
  intro k
  change toSeq (x.val + y.val) (k : ℤ) = _
  rw [l1Chebyshev.toSeq_add, ha, hb, Cached.add, read_row, Rat.cast_add]
  intro i hi
  rw [late a i (le_trans (le_max_left _ _) hi), late b i (le_trans (le_max_right _ _) hi), add_zero]

private theorem Reads.scale (q : ℚ) (ha : Reads a x) :
    Reads (scale q a) ((q : ℝ) • x) := by
  intro k
  change toSeq ((q : ℝ) • x.val) (k : ℤ) = _
  rw [l1Chebyshev.toSeq_smul, ha, Cached.scale, read_row, Rat.cast_mul]
  intro i hi
  rw [late a i hi, mul_zero]

private theorem Reads.neg (ha : Reads a x) : Reads (Cached.scale (-1) a) (-x) := by
  simpa only [Rat.cast_neg, Rat.cast_one, neg_one_smul] using ha.scale (-1)

private theorem Reads.empty (ha : Reads a x) (h : a.size = 0) : x = 0 := by
  apply Subtype.ext
  refine lpOneAlg.ext_toRealSeq (funext fun k => ?_)
  change lpOneAlg.toRealSeq x.val k = lpOneAlg.toRealSeq (0 : l1Chebyshev ν) k
  rw [ha.signed, late a _ (by omega), Rat.cast_zero, lpOneAlg.toRealSeq_zero, Pi.zero_apply]

private theorem reads_zero : Reads #[] (0 : Model ν) := by
  intro k
  change toSeq (0 : l1Chebyshev ν) _ = _
  rw [l1Chebyshev.toSeq_zero, late _ _ (by simp), Rat.cast_zero]

private theorem Reads.mul (ha : Reads a x) (hb : Reads b y) :
    Reads (Cached.mul a b) (x*y) := by
  unfold Cached.mul
  split
  · rename_i h
    rcases h with h | h
    · rw [ha.empty h, zero_mul]
      exact reads_zero
    rw [hb.empty h, mul_zero]
    exact reads_zero
  intro k
  change lpOneAlg.toRealSeq (x.val*y.val) (k : ℤ) = _
  have hz (j : ℤ) (hj : j ∉ laurentModes a.size) : lpOneAlg.toRealSeq x.val j = 0 := by
    rw [mem_laurentModes_iff] at hj
    rw [ha.signed, late a _ (by omega), Rat.cast_zero]
  have hs (n : ℕ) (hn : a.size+b.size ≤ n) : convolution a b n = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    dsimp only
    by_cases h : a.size ≤ ((i:ℤ)-a.size).natAbs
    · rw [late _ _ h, mul_zero]
    rw [late b _ (by omega), zero_mul]
  rw [mul_comm x.val, lpOneAlg.toRealSeq_mul_eq_finsum _ _ _ _ hz, read_row _ _ _ hs]
  unfold convolution laurentModes
  rw [Finset.sum_image]
  · push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [ha.signed, hb.signed]
  intro i _ j _ h
  dsimp only at h
  omega

private theorem relates :
    ops.Relates (CompPoly.Ops.realAlgebra (Model ν)) Reads where
  constant q := by
    change Reads (if q = 0 then #[] else #[q]) (algebraMap ℝ (Model ν) (q : ℝ))
    split
    · subst q
      rw [Rat.cast_zero, map_zero]
      exact reads_zero
    rw [Algebra.algebraMap_eq_smul_one]
    intro n
    change toSeq ((q : ℝ) • (1 : l1Chebyshev ν)) _ = _
    rw [l1Chebyshev.toSeq_smul, l1Chebyshev.toSeq_one]
    cases n with
    | zero => simp [Array.getD]
    | succ n =>
      rw [late _ _ (by simp), ite_eq_right (by omega)]
      simp
  add ha hb := ha.add hb
  sub ha hb := by
    simp only [CompPoly.Ops.realAlgebra, sub_eq_add_neg]
    exact ha.add hb.neg
  mul ha hb := ha.mul hb
  neg ha := ha.neg
  scale := fun q {_ _} ha => Reads.scale q ha

end Semantics

/-- Evaluate a polynomial on finite symmetric Laurent rows in nonnegative storage. -/
def eval (p : CompPoly L) (c : Fin L → Array ℚ) : Array ℚ := p.evalWith ops c

/-- The full cached row reads the same coefficient as the Laurent interpreter,
including at negative indices and beyond the support. -/
theorem eval_eq (p : CompPoly L) (c : Fin L → Array ℚ) (n : ℤ) :
    (eval p c).getD n.natAbs 0 = p.evalChebCoeff c n := by
  let : Fact (1 ≤ ((1 : PosReal) : ℝ)) := ⟨le_rfl⟩
  let a : Fin L → l1Chebyshev 1 := fun i => l1Chebyshev.natEmbed (l1Weighted.ofRatArray (c i))
  let x := fun i => l1Chebyshev.symmetricRetract 1 (a i)
  have ha (i : Fin L) (k : ℕ) : l1Chebyshev.toSeq (a i) (k : ℤ) = ((c i).getD k 0 : ℝ) := by
    simp [a]
  have hx (i : Fin L) : Reads (c i) (x i) := by
    intro k
    change l1Chebyshev.toSeq (l1Chebyshev.symmetrize (a i)) _ = _
    rw [l1Chebyshev.symmetrize_toSeq, Int.natAbs_natCast, ha]
  have h := (relates (ν:=1)).evalWith hx p
  rw [CompPoly.evalWith_realAlgebra] at h
  apply Rat.cast_injective (α:=ℝ)
  refine (h.signed n).symm.trans (Eq.trans ?_ (p.toSeq_evalBanach_eq_evalChebCoeff a c ha n))
  exact congrArg (fun y : l1Chebyshev 1 => l1Chebyshev.toSeq y n)
    (CompPoly.map_evalBanach (l1Chebyshev.symmetricSubalgebra 1).val p x)

/-! ## One table for the whole system -/

/-- Values and all first partials of the field at one centre. -/
structure Rows (L : ℕ) where
  values : Vector (Array ℚ) L
  partials : Vector (Vector (Array ℚ) L) L

/-- Bind this once outside the loops over comparison and leakage columns. -/
def rows (f : Fin L → CompPoly L) (c : Fin L → Array ℚ) : Rows L where
  values := Vector.ofFn fun i => eval (f i) c
  partials := Vector.ofFn fun i => Vector.ofFn fun j => eval ((f i).pderiv j) c

/-- A positive input mode contributes both translates. The constant contributes one. -/
private def variation (r : Rows L) (i j : Fin L) (k : ℕ) (n : ℤ) : ℚ :=
  let b := r.partials[i.val][j.val]
  if k = 0 then b.getD n.natAbs 0
  else b.getD (n-k).natAbs 0 + b.getD (n+k).natAbs 0

private def entry (r : Rows L) (i j : Fin L) (n k : ℕ) : ℚ :=
  match n with
  | 0 => if i = j then (if k = 0 then -1 else -2 * (-1 : ℚ) ^ k) else 0
  | l + 1 => (if i = j ∧ l + 1 = k then 2 * ((l : ℚ) + 1) else 0) +
      variation r i j k (↑(l + 2) : ℤ) - variation r i j k (l : ℤ)

/-- The raw coefficient equations, with the initial condition in row zero. -/
def ivpCoeffs (r : Rows L) (c : Fin L → Array ℚ) (p : Fin L → ℚ) (i : Fin L) : ℕ → ℚ
  | 0 => chebBoundaryQ (c i) (p i)
  | k + 1 => 2 * ((k : ℚ) + 1) * (c i).getD (k + 1) 0 +
      r.values[i.val].getD (k + 2) 0 - r.values[i.val].getD k 0

/-- Stored comparison columns through degree N, with the same out-of-range convention. -/
def comparisonColumns (r : Rows L) (N : ℕ) (i j : Fin L) (k : ℕ) : Array ℚ :=
  if k ≤ N then Array.ofFn fun n : Fin (N + 1) => entry r i j n k else #[]

/-- Norm of one component of the returned residual, with the full original support. -/
def Y₀Q (r : Rows L) (N : ℕ) (A : Fin L → Fin L → ℕ → Array ℚ)
    (c : Fin L → Array ℚ) (ρ : ℚ) (f : Fin L → CompPoly L) (p : Fin L → ℚ) (l : Fin L) : ℚ :=
  ∑ n : Fin (MY f c N + 1),
    |blockActionQ (N := N) (fun i j k => A i j k.val)
      (fun _ k => (2 * (k : ℚ))⁻¹) (ivpCoeffs r c p) l n| * ρ ^ (n : ℕ)

/-- Weighted leakage of a column, including inputs beyond the stored matrix. -/
def colNormS (r : Rows L) (N : ℕ) (A D : Fin L → Fin L → ℕ → Array ℚ)
    (ρ : ℚ) (l j : Fin L) (k : ℕ) : ℚ :=
  let w := fun x : Fin L × Fin (N + 1) =>
    (if k ≤ N then (D x.1 j k).getD x.2 0 else 0) - entry r x.1 j x.2 k
  let s := Finset.univ.filter fun x => w x ≠ 0
  ∑ n : Fin (N + 1), |∑ x ∈ s, (A l x.1 x.2).getD n 0 * w x| * ρ ^ (n : ℕ)

variable (N : ℕ) (A D : Fin L → Fin L → ℕ → Array ℚ)

/-- The cached rows give the raw residual at every output index. -/
theorem ivpCoeffs_eq (f : Fin L → CompPoly L) (c : Fin L → Array ℚ) (p : Fin L → ℚ) :
    ivpCoeffs (rows f c) c p = compPolyIvpCoeffsQ f c p := by
  funext i k
  cases k with
  | zero => rfl
  | succ k =>
    simp only [ivpCoeffs, rows, Vector.getElem_ofFn, compPolyIvpCoeffsQ,
      ← eval_eq, Int.natAbs_natCast]

private theorem entry_eq (f : Fin L → CompPoly L) (c : Fin L → Array ℚ) :
    entry (rows f c) = dfFast f c := by
  funext i j n k
  cases n with
  | zero => rfl
  | succ n =>
    simp only [entry, variation, rows, Vector.getElem_ofFn, dfFast, dphiFast, evalChebFast_eq, eval_eq]

/-- The comparison given to the inverse proposal is unchanged. -/
theorem comparisonColumns_eq (f : Fin L → CompPoly L) (c : Fin L → Array ℚ) :
    comparisonColumns (rows f c) N = ChebyshevIVP.comparisonColumns N f c := by
  funext i j k
  rw [comparisonColumns, ChebyshevIVP.comparisonColumns, entry_eq]

/-- The cached residual has exactly the original component price. -/
theorem Y₀Q_eq (c : Fin L → Array ℚ) (ρ : ℚ) (f : Fin L → CompPoly L)
    (p : Fin L → ℚ) (l : Fin L) :
    Y₀Q (rows f c) N A c ρ f p l = ChebyshevIVP.Y₀Q N A c ρ f p l := by
  rw [Y₀Q, ivpCoeffs_eq]
  rfl

/-- Leakage is unchanged for every input column, independently of how the
comparison matrix D and return matrix A were obtained. -/
theorem colNormS_eq (c : Fin L → Array ℚ) (ρ : ℚ) (f : Fin L → CompPoly L)
    (l j : Fin L) (k : ℕ) :
    colNormS (rows f c) N A D ρ l j k = ChebyshevIVP.colNormS N A D c ρ f l j k := by
  rw [colNormS, entry_eq]
  rfl

end ChebyshevIVP.Cached
