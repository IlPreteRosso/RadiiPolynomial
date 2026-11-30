import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.RawBox

/-! Decode the 21 preconditioned head rows as true two-parameter
polynomial identities. The three-index representation places their
spatial exponent at 0, so the same no-carry proof applies. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
set_option maxRecDepth 4096
open Finset Polynomial Box
open RadiiPolynomial.PackedPolynomial
open scoped Polynomial

def headInput3 (i j : ℕ) : Poly3 := arrayPoly 197 (headInput i j)
def headRaw3 (j : ℕ) : Poly3 := arrayPoly 197 (headRaw j)
def headTable3 (i : ℕ) : Poly3 := arrayPoly 197 (headArray i)
def headEquation3 (i : ℕ) : Poly3 :=
  ∑ j ∈ Finset.range 21, headInput3 i j * headRaw3 j

private theorem foldl_poly (s : List ℕ) (f : ℕ → Expr) (e : Expr) :
    (s.foldl (fun x j => x.add (f j)) e).poly =
      e.poly + (s.map fun i => (f i).poly).sum := by
  induction s generalizing e with
  | nil => simp
  | cons i s ih => simp [ih, Expr.poly, add_assoc]

attribute [local irreducible] tableExpr

private theorem head_equation_flattens_aux (a f : ℕ → Array ℤ) :
    flatten 197 (∑ j ∈ Finset.range 21, arrayPoly 197 (a j) * arrayPoly 197 (f j)) =
      ((List.range 21).foldl (fun (e : Expr) (j : ℕ) => e.add ((tableExpr (a j)).mul (tableExpr (f j)))) (Expr.const 0)).poly := by
  rw [foldl_poly]
  simp only [Expr.poly, C_0, zero_add, map_sum, map_mul, allInputTable]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

private theorem head_equation_flattens (i : ℕ) :
    flatten 197 (headEquation3 i) = (headFormula i).poly :=
  head_equation_flattens_aux (headInput i) headRaw

private theorem headCoord_at (p : Index) (hp : p ∈ carryBox 197) (hk : p.1 = 0) :
    address 197 p % 197 = p.2.1 ∧ (address 197 p / 197) = p.2.2 := by
  have h := unaddress_address (by decide : 0 < 197) p hp.1 hp.2
  refine ⟨congrArg (fun p : Index => p.2.1) h, ?_⟩
  change (p.2.1+197*(p.2.2+197*p.1))/197 = p.2.2
  rw [hk, mul_zero, add_zero, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hp.1, zero_add]

private theorem outOfBoxInv (i j : ℕ) (n m : ℤ)
    (h : 24 < n.natAbs ∨ 24 < m.natAbs) : inverseInt i j n m = 0 := by
  have h' : ¬(i ≤ 20 ∧ j ≤ 20 ∧ n.natAbs ≤ 24 ∧ m.natAbs ≤ 24) := by omega
  rw [inverseInt, inverseCoefficient, ite_eq_right h']
  unfold snap
  rw [zero_mul, zero_add]
  apply Int.floor_eq_iff.mpr
  norm_num

private theorem input_rect (i j : ℕ) : Rect (headInput3 i j) (0,48,48) := by
  apply arrayPoly_rect (by decide)
  intro p hp hne
  have hi : address 197 p < headSlot 48 48 + 1 := by
    by_contra! h
    simp [headInput, not_lt_of_ge h] at hne
  have hi' : p.2.1 + 197*(p.2.2+197*p.1) < 48+197*48+1 := hi
  have hk : p.1 = 0 := by omega
  have hc := headCoord_at p hp hk
  have he : (headInput i j)[address 197 p]?.getD 0 =
      inverseInt i j ((p.2.1 : ℤ)-24) ((p.2.2 : ℤ)-24) := by
    rw [headInput, Array.getElem?_ofFn, dite_eq_left hi]
    change inverseInt i j (((address 197 p % 197 : ℕ) : ℤ)-24)
      (((address 197 p / 197 : ℕ) : ℤ)-24) = _
    rw [hc.1,hc.2]
  rw [he] at hne
  change p.2.1 + 197*(p.2.2 + 197*p.1) < 48+197*48+1 at hi
  have hn : p.2.1 ≤ 48 := by
    by_contra! h
    apply hne
    apply outOfBoxInv
    left
    have hsgn : 0 ≤ (p.2.1:ℤ)-24 := by omega
    have hc := Int.natAbs_of_nonneg hsgn
    omega
  change p.1 ≤ 0 ∧ p.2.1 ≤ 48 ∧ p.2.2 ≤ 48
  exact ⟨hk.le,hn,by omega⟩

theorem raw_rect (j : ℕ) : Rect (headRaw3 j) (0,148,148) := by
  apply arrayPoly_rect (by decide)
  intro p hp hne
  have hi : address 197 p < headSlot 148 148 + 1 := by
    by_contra! h
    simp [headRaw, not_lt_of_ge h] at hne
  have hi' : p.2.1 + 197*(p.2.2+197*p.1) < 148+197*148+1 := hi
  have hk : p.1 = 0 := by omega
  have hc := headCoord_at p hp hk
  have he : (headRaw j)[address 197 p]?.getD 0 =
      rawCoeff j ((p.2.1 : ℤ)-74) ((p.2.2 : ℤ)-74) := by
    rw [headRaw, Array.getElem?_ofFn, dite_eq_left hi]
    change rawCoeff j (((address 197 p % 197 : ℕ) : ℤ)-74)
      (((address 197 p / 197 : ℕ) : ℤ)-74) = _
    rw [hc.1,hc.2]
  rw [he] at hne
  change p.2.1 + 197*(p.2.2 + 197*p.1) < 148+197*148+1 at hi
  have hn : p.2.1 ≤ 148 := by
    by_contra! h
    apply hne
    have hsgn : 0 ≤ (p.2.1:ℤ)-74 := by omega
    have hc := Int.natAbs_of_nonneg hsgn
    have hf : 74 < ((p.2.1:ℤ)-74).natAbs := by omega
    simp [rawCoeff, not_le_of_gt hf]
  change p.1 ≤ 0 ∧ p.2.1 ≤ 148 ∧ p.2.2 ≤ 148
  exact ⟨hk.le,hn,by omega⟩

private theorem table_rect (i : ℕ) : Rect (headTable3 i) (0,196,196) := by
  apply arrayPoly_rect (by decide)
  intro p hp hne
  have hi : address 197 p < 197*197 := by
    by_contra! h
    simp [headArray, not_lt_of_ge h] at hne
  change p.2.1 + 197*(p.2.2 + 197*p.1) < 197*197 at hi
  exact ⟨by omega, Nat.le_of_lt_succ hp.1, Nat.le_of_lt_succ hp.2⟩

private theorem equation_rect (i : ℕ) : Rect (headEquation3 i) (0,196,196) := by
  unfold headEquation3
  induction (Finset.range 21) using Finset.induction_on with
  | empty => simp [Rect]
  | insert j s hj hs =>
    rw [Finset.sum_insert hj]
    exact ((input_rect i j).mul (raw_rect j)).add hs

private theorem polyEq_of_sumdiff (f g : Expr)
    (h : (f.add (scalar (-1) g)).poly = 0) : f.poly = g.poly := by
  apply sub_eq_zero.mp
  simpa only [Expr.poly, scalar, map_neg, map_one, neg_mul, one_mul, sub_eq_add_neg] using h

private theorem compareHeadBoxes {a b : Poly3}
    (ha : Rect a (0,196,196)) (hb : Rect b (0,196,196))
    (h : flatten 197 a = flatten 197 b) : a=b :=
  flatten_injOn 197 (by decide) (ha.carry (by decide) (by decide))
    (hb.carry (by decide) (by decide)) h

theorem head_box_identity (i : Fin 21) : headEquation3 i = headTable3 i := by
  have hRight : flatten 197 (headTable3 i) = (tableExpr (headArray i)).poly := allInputTable 197 _
  have he := polyEq_of_sumdiff (headFormula i) (tableExpr (headArray i)) (head_polynomial_identity i)
  exact compareHeadBoxes (equation_rect i) (table_rect i)
    (((head_equation_flattens i).trans he).trans hRight.symm)

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
