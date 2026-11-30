import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.PackedDerivative
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.RawBox

/-! The exact derivative multiplier word check deinterleaved in
the spatial and both parameter directions. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open Box Polynomial RadiiPolynomial.PackedPolynomial
open scoped Polynomial

set_option maxRecDepth 4096

def centerD3 : Poly3 := arrayPoly 101 dCenter
def betaD3 : Poly3 := arrayPoly 101 dBeta
def multiplierTable3 : Poly3 := arrayPoly 101 dArray

private def scalar3 (s : ℤ) : Poly3 := AddMonoidAlgebra.single 0 s

private def dExpression3 (u b : Poly3) (o : Index) : Poly3 :=
  b * (AddMonoidAlgebra.single o (scale^2) + scalar3 (-3)*(u*u))

def multiplierExpression3 : Poly3 := dExpression3 centerD3 betaD3 (40,48,48)

private def dExpression (u b : Array ℤ) (o : Index) : Expr :=
  (tableExpr b).mul ((Expr.shift (address 101 o) (.const (scale^2))).add
    (scalar (-3) ((tableExpr u).mul (tableExpr u))))

attribute [local irreducible] tableExpr

private theorem dExpression_flat (u b : Array ℤ) (o : Index) :
    flatten 101 (dExpression3 (arrayPoly 101 u) (arrayPoly 101 b) o) =
      (dExpression u b o).poly := by
  have hmono (i : Index) (z : ℤ) :
      flatten 101 (AddMonoidAlgebra.single i z) = C z * X^(address 101 i) := by
    rw [flatten_single,C_mul_X_pow_eq_monomial]
  have hscalar (z : ℤ) : flatten 101 (scalar3 z) = C z := by
    rw [scalar3,hmono,map_zero,pow_zero,mul_one]
  simp only [dExpression3, dExpression, map_add, map_mul, allInputTable,
    hmono,hscalar,Expr.poly,scalar]

private theorem dCenter_coord (p : Index) (hp : p ∈ carryBox 101)
    (hi : address 101 p < dSlot 40 48 48+1) :
    dCenter[address 101 p]?.getD 0 =
      if p.2.1 ≤48 ∧ p.2.2 ≤48 then
        centerInt ((p.1:ℤ)-20) ((p.2.1:ℤ)-24) ((p.2.2:ℤ)-24) else 0 := by
  have he : dCoords (address 101 p)=p :=
    unaddress_address (by decide) p hp.1 hp.2
  simp [dCenter,hi,he]

theorem centerD_rect : Rect centerD3 (40,48,48) := by
  apply arrayPoly_rect (by decide)
  intro p hp hne
  have hi : address 101 p < dSlot 40 48 48+1 := by
    by_contra! h
    simp [dCenter,not_lt_of_ge h] at hne
  rw [dCenter_coord p hp hi] at hne
  have hnm : p.2.1≤48 ∧ p.2.2≤48 := by
    by_contra h
    exact hne (ite_eq_right h)
  change p.2.1+101*(p.2.2+101*p.1)<48+101*(48+101*40)+1 at hi
  exact ⟨by omega,hnm.1,hnm.2⟩

theorem betaD_rect : Rect betaD3 (0,4,4) := by
  apply arrayPoly_rect (by decide)
  intro p hp hne
  have hi : address 101 p < dSlot 0 3 4 + 1 := by
    by_contra! h
    simp [dBeta,not_lt_of_ge h] at hne
  have hcoords : dCoords (address 101 p)=p :=
    unaddress_address (by decide) p hp.1 hp.2
  have he : dBeta[address 101 p]?.getD 0 =
    if p.2.1 = 2 then
      if p.2.2 = 2 then 1300 else if p.2.2=0 ∨ p.2.2=4 then 6 else 0
    else if p.2.1=1 ∨ p.2.1=3 then
      if p.2.2=2 then -6 else if p.2.2=0 ∨ p.2.2=4 then 3 else 0
    else 0 := by simp [dBeta,hi,hcoords]
  rw [he] at hne
  change p.2.1+101*(p.2.2+101*p.1)<3+101*4+1 at hi
  change p.1≤0 ∧ p.2.1≤4 ∧ p.2.2≤4
  refine ⟨by omega,?_,by omega⟩
  by_contra! hgt
  rw [ite_eq_right (by omega : p.2.1≠2),ite_eq_right (by omega : ¬(p.2.1=1 ∨ p.2.1=3))] at hne
  exact hne rfl

private theorem multiplier_rect : Rect multiplierExpression3 (80,100,100) := by
  have hs (z : ℤ) : Rect (scalar3 z) (0,0,0) := Rect.single _ _
  have hi : Rect (AddMonoidAlgebra.single ((40,48,48):Index) (scale^2)) (40,48,48) :=
    Rect.single _ _
  have hq : Rect (scalar3 (-3)*(centerD3*centerD3)) (80,96,96) :=
    (hs (-3)).mul (centerD_rect.mul centerD_rect)
  have hv : Rect (AddMonoidAlgebra.single ((40,48,48):Index) (scale^2) +
               scalar3 (-3)*(centerD3*centerD3)) (80,96,96) :=
    (hi.mono (by decide) (by decide) (by decide)).add hq
  exact betaD_rect.mul hv

private theorem multiplier_table_rect : Rect multiplierTable3 (80,100,100) := by
  apply arrayPoly_rect (by decide)
  intro p hp hne
  have hi : address 101 p < 81*101*101 := by
    by_contra! h
    simp [dArray,not_lt_of_ge h] at hne
  change p.2.1+101*(p.2.2+101*p.1)<81*101*101 at hi
  exact ⟨by omega,Nat.le_of_lt_succ hp.1,Nat.le_of_lt_succ hp.2⟩

private theorem dPolyEq (a b : Expr) (h : (a.add (scalar (-1) b)).poly = 0) :
    a.poly = b.poly := by
  apply sub_eq_zero.mp
  simpa only [Expr.poly,scalar,map_neg,map_one,one_mul,neg_mul,sub_eq_add_neg] using h

private theorem compareD {a b : Poly3} (ha : Rect a (80,100,100))
    (hb : Rect b (80,100,100)) (he : flatten 101 a = flatten 101 b) : a=b :=
  flatten_injOn 101 (by decide) (ha.carry (by decide) (by decide))
    (hb.carry (by decide) (by decide)) he

theorem multiplier_box_identity : multiplierExpression3 = multiplierTable3 := by
  have h₁ : flatten 101 multiplierExpression3 = (dExpression dCenter dBeta (40,48,48)).poly :=
    dExpression_flat _ _ _
  have h₂ : (dExpression dCenter dBeta (40,48,48)).poly = (tableExpr dArray).poly :=
    dPolyEq _ _ derivative_multiplier_identity
  have h₃ : flatten 101 multiplierTable3 = (tableExpr dArray).poly := allInputTable 101 dArray
  exact compareD multiplier_rect multiplier_table_rect ((h₁.trans h₂).trans h₃.symm)

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
