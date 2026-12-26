import RadiiPolynomial.Examples.Marchal.Proof.Signed.Rectified

/-! Rectangular meaning of the arithmetic expressions.
These lifts retain both exponents and the two Gaussian components. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.PackedGamma
open RadiiPolynomial.PackedPolynomial RadiiPolynomial.PackedPolynomial.Rectangular
open Polynomial
open scoped Polynomial

noncomputable section

abbrev Biv := (ℤ[X])[X]
def flat (p : Biv) : ℤ[X] := p.eval (X^W)

structure Box (p : Biv) (k n : ℕ) : Prop where
  outer : p.natDegree ≤ n
  rows : ∀ j, (p.coeff j).natDegree ≤ k

lemma Box.mono {p : Biv} {k n k' n' : ℕ}
    (h : Box p k n) (hk : k ≤ k') (hn : n ≤ n') : Box p k' n' :=
  ⟨h.outer.trans hn,fun _ => (h.rows _).trans hk⟩

lemma Box.add {p q : Biv} {k n : ℕ} (hp : Box p k n) (hq : Box q k n) :
    Box (p+q) k n := by
  refine ⟨(natDegree_add_le p q).trans (max_le hp.outer hq.outer),fun j => ?_⟩
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (hp.rows j) (hq.rows j))

lemma Box.neg {p : Biv} {k n : ℕ} (h : Box p k n) : Box (-p) k n := by
  refine ⟨by simpa only [natDegree_neg] using h.outer, fun j => ?_⟩
  rw [coeff_neg, natDegree_neg]
  exact h.rows j

lemma Box.mul {p q : Biv} {k n l m : ℕ} (hp : Box p k n) (hq : Box q l m) :
    Box (p*q) (k+l) (n+m) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp.outer hq.outer),fun j => ?_⟩
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_mul_le.trans (Nat.add_le_add (hp.rows i.1) (hq.rows i.2))

def monomial2 (k n : ℕ) : Biv := monomial n (X^k)
def scalar (a : ℤ) : Biv := C (C a)

lemma Box.monoTerm (k n : ℕ) : Box (monomial2 k n) k n := by
  refine ⟨natDegree_monomial_le _,fun i => ?_⟩
  unfold monomial2
  rw [coeff_monomial_apply]
  split_ifs <;> simp

lemma Box.scalarTerm (a : ℤ) : Box (scalar a) 0 0 := by
  refine ⟨by simp [scalar], fun j => ?_⟩
  unfold scalar
  rw [coeff_C]
  split_ifs <;> simp

lemma Box.gridTerm (k n : ℕ) (f : ℕ → ℕ → ℤ) : Box (grid (n+1) (k+1) f) k n := by
  refine ⟨?_,fun i => grid_row_degree _ _ i _⟩
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  unfold grid
  simp only [finsetSum_coeff, coeff_monomial_apply]
  refine Finset.sum_eq_zero fun a ha => ?_
  have ha' := Finset.mem_range.mp ha
  rw [ite_eq_right (by omega)]

@[simp] lemma flat_add (p q : Biv) : flat (p+q) = flat p + flat q := eval_add
@[simp] lemma flat_mul (p q : Biv) : flat (p*q) = flat p * flat q := eval_mul
@[simp] lemma flat_neg (p : Biv) : flat (-p) = -flat p := eval_neg p _
@[simp] lemma flat_mono (k n : ℕ) : flat (monomial2 k n) = X^(W*n+k) := by
  simp only [flat, monomial2, eval_monomial, ← pow_mul, ← pow_add]
  rw [Nat.add_comm]
@[simp] lemma flat_scalar (a : ℤ) : flat (scalar a) = C a := eval_C

structure Meaning (r : Rect) where
  re : Biv
  im : Biv
  re_box : Box re (2*r.k) (2*r.n)
  im_box : Box im (2*r.k) (2*r.n)
  re_flat : flat re = r.val.re.poly
  im_flat : flat im = r.val.im.poly

def Meaning.leaf (k n den : ℕ) (f : ℤ → ℤ → ℤ×ℤ) (h : 2*k < W) :
    Meaning (make k n den f) where
  re := grid (2*n+1) (2*k+1) (fun j i => (f i j).1)
  im := grid (2*n+1) (2*k+1) (fun j i => (f i j).2)
  re_box := Box.gridTerm _ _ _
  im_box := Box.gridTerm _ _ _
  re_flat := (make_re_poly k n den f h).symm
  im_flat := (make_im_poly k n den f h).symm

def alignedComponent (q : ℤ) (k n : ℕ) (p : Biv) : Biv :=
  scalar q * p * monomial2 k n

lemma alignedBox {p : Biv} {k n : ℕ} (h : Box p (2*k) (2*n))
    {l m : ℕ} (hk : k ≤ l) (hn : n ≤ m) (a : ℤ) :
    Box (alignedComponent a (l-k) (m-n) p) (2*l) (2*m) := by
  exact (((Box.scalarTerm a).mul h).mul (Box.monoTerm (l-k) (m-n))).mono
    (k' := 2*l) (n' := 2*m) (by omega) (by omega)

lemma flat_aligned (p : Biv) (q : Expr) (h : flat p = q.poly)
    (a : ℤ) (k n : ℕ) :
    flat (alignedComponent a k n p) = (Expr.shift (W*n+k) (constMul a q)).poly := by
  simp [alignedComponent, h, constMul, Expr.poly]

def Meaning.add {r s : Rect} (a : Meaning r) (b : Meaning s) : Meaning (r.add s) where
  re := alignedComponent (max r.den s.den/r.den : ℕ) (max r.k s.k-r.k) (max r.n s.n-r.n) a.re +
    alignedComponent (max r.den s.den/s.den : ℕ) (max r.k s.k-s.k) (max r.n s.n-s.n) b.re
  im := alignedComponent (max r.den s.den/r.den : ℕ) (max r.k s.k-r.k) (max r.n s.n-r.n) a.im +
    alignedComponent (max r.den s.den/s.den : ℕ) (max r.k s.k-s.k) (max r.n s.n-s.n) b.im
  re_box := (alignedBox a.re_box (le_max_left _ _) (le_max_left _ _) _).add
    (alignedBox b.re_box (le_max_right _ _) (le_max_right _ _) _)
  im_box := (alignedBox a.im_box (le_max_left _ _) (le_max_left _ _) _).add
    (alignedBox b.im_box (le_max_right _ _) (le_max_right _ _) _)
  re_flat := by simp only [flat_add, flat_aligned _ _ a.re_flat, flat_aligned _ _ b.re_flat,
    Rect.add, Rect.align, CExpr.scale, CExpr.shift, CExpr.add, Expr.poly]
  im_flat := by simp only [flat_add, flat_aligned _ _ a.im_flat, flat_aligned _ _ b.im_flat,
    Rect.add, Rect.align, CExpr.scale, CExpr.shift, CExpr.add, Expr.poly]

def Meaning.scale {r : Rect} (a : Meaning r) (q : ℤ) : Meaning (r.scale q) where
  re := scalar q*a.re
  im := scalar q*a.im
  re_box := ((Box.scalarTerm q).mul a.re_box).mono (by simp [Rect.scale]) (by simp [Rect.scale])
  im_box := ((Box.scalarTerm q).mul a.im_box).mono (by simp [Rect.scale]) (by simp [Rect.scale])
  re_flat := by simp [a.re_flat, Rect.scale, CExpr.scale, constMul, Expr.poly]
  im_flat := by simp [a.im_flat, Rect.scale, CExpr.scale, constMul, Expr.poly]

def Meaning.mul {r s : Rect} (a : Meaning r) (b : Meaning s) : Meaning (r.mul s) where
  re := a.re*b.re + -(a.im*b.im)
  im := a.re*b.im + a.im*b.re
  re_box := ((a.re_box.mul b.re_box).add (a.im_box.mul b.im_box).neg).mono
    (by simp [Rect.mul, Nat.mul_add]) (by simp [Rect.mul, Nat.mul_add])
  im_box := ((a.re_box.mul b.im_box).add (a.im_box.mul b.re_box)).mono
    (by simp [Rect.mul, Nat.mul_add]) (by simp [Rect.mul, Nat.mul_add])
  re_flat := by simp [a.re_flat, a.im_flat, b.re_flat, b.im_flat,
    Rect.mul, CExpr.mul, constMul, Expr.poly]
  im_flat := by simp [a.re_flat, a.im_flat, b.re_flat, b.im_flat,
    Rect.mul, CExpr.mul, Expr.poly]

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
