import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.ExceptionPlanes
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.HeadBox
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.PackedExceptional

/-! Injective flattening at radix 149 for the exact exceptional defect rows. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open Finset Polynomial Box RadiiPolynomial.PackedPolynomial
open scoped Polynomial
set_option maxRecDepth 4096

def excAEntry (i k n m : ℕ) : ℤ := inverseInt i k ((n:ℤ)-24) ((m:ℤ)-24)
def excDEntry (k j n m : ℕ) : ℤ := rawDerivAt k j ((n:ℤ)-50) ((m:ℤ)-50)
def excEEntry (e : Fin 8) (i n m : ℕ) : ℤ := exceptionCoeff e i ((n:ℤ)-74) ((m:ℤ)-74)

def excA (i k : ℕ) := arrayPoly 149 (exceptionPlaneArray 48 (excAEntry i k))
def excD (k j : ℕ) := arrayPoly 149 (exceptionPlaneArray 100 (excDEntry k j))
def excE (e : Fin 8) (i : ℕ) := arrayPoly 149 (exceptionPlaneArray 148 (excEEntry e i))

def defectDenom : ℤ := derivativeDenom*scale

def excDelta (i j : ℕ) := AddMonoidAlgebra.single (0,74,74) (if i=j then defectDenom else 0)
def excEq (i j : ℕ) : Poly3 := excDelta i j - ∑ k ∈ range 21, excA i k * excD k j

theorem excAEntry_zero (i k n m : ℕ) (h : 48<n ∨ 48<m) : excAEntry i k n m=0 := by
  have hn' : ¬(i≤20 ∧ k≤20 ∧ ((n:ℤ)-24).natAbs≤24 ∧ ((m:ℤ)-24).natAbs≤24) := by omega
  rw [excAEntry,inverseInt,inverseCoefficient,ite_eq_right hn']
  unfold snap
  rw [zero_mul,zero_add]
  apply Int.floor_eq_iff.mpr
  norm_num

theorem excDEntry_zero (k j n m : ℕ) (h : 100<n ∨ 100<m) : excDEntry k j n m=0 := by
  have hn : 50<((n:ℤ)-50).natAbs ∨ 50<((m:ℤ)-50).natAbs := by omega
  have hnm : ¬((n:ℤ)-50=0 ∧ (m:ℤ)-50=0) := by omega
  rcases hn with hn | hm
  · simp [excDEntry,rawDerivAt,derivativeCoeff,not_le_of_gt hn,hnm]
  · simp [excDEntry,rawDerivAt,derivativeCoeff,not_le_of_gt hm,hnm]

theorem excEEntry_zero (e : Fin 8) (i n m : ℕ) (h : 148<n ∨ 148<m) : excEEntry e i n m=0 := by
  have hn : 74<((n:ℤ)-74).natAbs ∨ 74<((m:ℤ)-74).natAbs := by omega
  rcases hn with hn | hm
  · simp [excEEntry,exceptionCoeff,not_le_of_gt hn]
  · simp [excEEntry,exceptionCoeff,not_le_of_gt hm]

private theorem plane_rect (r : ℕ) (hr : r<149) (f : ℕ → ℕ → ℤ)
    (hf : ∀ n m, r<n ∨ r<m → f n m=0) :
    Rect (arrayPoly 149 (exceptionPlaneArray r f)) (0,r,r) := by
  apply arrayPoly_rect (by decide)
  intro p hp hne
  have hi : address 149 p < r+149*r+1 := by
    by_contra! hh
    simp [exceptionPlaneArray,not_lt_of_ge hh] at hne
  have hz : p.1=0 := by
    change p.2.1+149*(p.2.2+149*p.1) < r+149*r+1 at hi
    omega
  have he : address 149 p = p.2.1+149*p.2.2 := by simp [address,hz]
  have ha : address 149 p %149 = p.2.1 := by
    rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp.1]
  have hb : address 149 p /149 = p.2.2 := by
    rw [he,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hp.1,zero_add]
  have hv : (exceptionPlaneArray r f)[address 149 p]?.getD 0 = f p.2.1 p.2.2 := by
    rw [exceptionPlaneArray,Array.getElem?_ofFn,dite_eq_left hi]
    change f (address 149 p %149) (address 149 p /149)=_
    rw [ha,hb]
  rw [hv] at hne
  have hh : ¬(r<p.2.1 ∨ r<p.2.2) := fun h => hne (hf _ _ h)
  change p.1≤0 ∧ p.2.1≤r ∧ p.2.2≤r
  exact ⟨hz.le,by omega,by omega⟩

private theorem rect_neg (a : Poly3) (r : Index) (h : Rect a r) : Rect (-a) r := by
  intro p hp
  apply h p
  simpa only [Finsupp.mem_support_iff,AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,neg_ne_zero] using hp

private theorem eq_rect (i j : ℕ) : Rect (excEq i j) (0,148,148) := by
  unfold excEq
  have hsum : Rect (∑ k ∈ range 21, excA i k * excD k j) (0,148,148) := by
    induction (range 21) using Finset.induction_on with
    | empty => simp [Rect]
    | insert k s hk ih =>
      rw [sum_insert hk]
      exact ((plane_rect 48 (by decide) _ (excAEntry_zero i k)).mul
        (plane_rect 100 (by decide) _ (excDEntry_zero k j))).add ih
  have hd : Rect (excDelta i j) (0,148,148) :=
    (Rect.single _ _).mono (by decide) (by decide) (by decide)
  rw [sub_eq_add_neg]
  exact hd.add (rect_neg _ _ hsum)

private theorem foldl_poly (s : List ℕ) (f : ℕ → Expr) (e : Expr) :
    (s.foldl (fun x j => x.add (f j)) e).poly =
      e.poly + (s.map fun i => (f i).poly).sum := by
  induction s generalizing e with
  | nil => simp
  | cons i s ih => simp [ih, Expr.poly, add_assoc]

private def excFormula (i j : ℕ) : Expr :=
  (List.range 21).foldl (fun e k => e.add (scalar (-1)
    ((tableExpr (exceptionPlaneArray 48 (excAEntry i k))).mul
      (tableExpr (exceptionPlaneArray 100 (excDEntry k j))))))
    (Expr.shift (74+149*74) (.const (if i=j then defectDenom else 0)))

attribute [local irreducible] tableExpr

private theorem flatten_formula_aux (a d : ℕ → Array ℤ) (z : ℤ) :
    flatten 149 (AddMonoidAlgebra.single (0,74,74) z -
      ∑ k ∈ range 21, arrayPoly 149 (a k)*arrayPoly 149 (d k)) =
      ((List.range 21).foldl (fun e k => e.add (scalar (-1)
        ((tableExpr (a k)).mul (tableExpr (d k)))))
        (Expr.shift (74+149*74) (.const z))).poly := by
  rw [foldl_poly,map_sub,flatten_single,map_sum]
  simp only [map_mul,allInputTable,Expr.poly,scalar,map_neg,map_one,neg_mul,one_mul]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Finset.sum_neg_distrib,
    C_mul_X_pow_eq_monomial,sub_eq_add_neg]
  rfl

private theorem flatten_formula (i j : ℕ) :
    flatten 149 (excEq i j) = (excFormula i j).poly :=
  flatten_formula_aux (fun k => exceptionPlaneArray 48 (excAEntry i k))
    (fun k => exceptionPlaneArray 100 (excDEntry k j)) (if i=j then defectDenom else 0)

private theorem polyEq_of_sumdiff (f g : Expr)
    (h : (f.add (scalar (-1) g)).poly = 0) : f.poly = g.poly := by
  apply sub_eq_zero.mp
  simpa only [Expr.poly,scalar,map_neg,map_one,neg_mul,one_mul,sub_eq_add_neg] using h

private theorem compareBoxes {a b : Poly3}
    (ha : Rect a (0,148,148)) (hb : Rect b (0,148,148))
    (h : flatten 149 a = flatten 149 b) : a=b :=
  flatten_injOn 149 (by decide) (ha.carry (by decide) (by decide))
    (hb.carry (by decide) (by decide)) h

attribute [local irreducible] excEq excA excD excFormula exceptionPlaneArray excAEntry excDEntry excEEntry

theorem exceptional_box_identity (e : Fin 8) (i : Fin 21) :
    excEq i (actualJ e) = excE e i := by
  have hCheck : ((excFormula i (actualJ e)).add
      (scalar (-1) (tableExpr (exceptionPlaneArray 148 (excEEntry e i))))).poly = 0 := by
    -- Both sides use the exact same ordered finite arrays.
    unfold excFormula exceptionPlaneArray excAEntry excDEntry excEEntry
    exact exception_row_identity e i
  have hEq := polyEq_of_sumdiff _ _ hCheck
  have hRect : Rect (excE e i) (0,148,148) :=
    plane_rect 148 (by decide) _ (excEEntry_zero e i)
  have hRight : flatten 149 (excE e i) = (tableExpr (exceptionPlaneArray 148 (excEEntry e i))).poly :=
    allInputTable 149 _
  exact compareBoxes (eq_rect i (actualJ e)) hRect ((flatten_formula i (actualJ e)).trans (hEq.trans hRight.symm))

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
