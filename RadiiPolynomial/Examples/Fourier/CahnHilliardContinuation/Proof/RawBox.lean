import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.PackedY
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.ArrayRealization

/-! Lift the exact raw residual polynomial identity back from a univariate
packed check to the three independent nonnegative exponents. -/

noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open Box
open Polynomial
open RadiiPolynomial.PackedPolynomial
open scoped Polynomial

theorem allInputTable (w : ℕ) (a : Array ℤ) :
    flatten w (arrayPoly w a) = (tableExpr a).poly := by
  unfold tableExpr
  apply arrayPoly_flattens
  by_cases ha : a.size = 0
  · simp [ha]
  · exact ((Nat.log2_lt ha).mp (Nat.lt_succ_self _)).le

private def s3 (z : ℤ) : Poly3 := AddMonoidAlgebra.single 0 z
private def m3 (t : Index) : Poly3 := AddMonoidAlgebra.single t 1
private def a3 : Array ℤ → Poly3 := arrayPoly 149
def rawCenter3 : Poly3 := a3 centerArray
def rawLap3 : Poly3 := a3 lapArray
def rawBeta3 : Poly3 := a3 betaArray
def rawTable3 : Poly3 := a3 rawArray

private def cubicOf3 (u : Poly3) (m p q : Index) : Poly3 :=
  (s3 (20*scale^2) * u) * m3 m +
      (s3 (-20)*(u*u*u) +
        (AddMonoidAlgebra.single p (-(scale^3)) +
         AddMonoidAlgebra.single q (-(scale^3))))

def rawCubic3 : Poly3 := cubicOf3 rawCenter3 (40,48,48) (60,72,71) (60,72,73)
private def equationOf3 (u l b : Array ℤ) (m p q : Index) : Poly3 :=
  a3 l + a3 b * cubicOf3 (a3 u) m p q

def rawEquation3 : Poly3 := equationOf3 centerArray lapArray betaArray (40,48,48) (60,72,71) (60,72,73)

private def equationExpr (u l b : Array ℤ) (m p q : Index) : Expr :=
  let t := tableExpr u
  let cLow := Expr.shift (address 149 p) (.const (-(scale^3)))
  let cHigh := Expr.shift (address 149 q) (.const (-(scale^3)))
  let v := (.shift (address 149 m) (scalar (20*scale^2) t) : Expr).add
    ((scalar (-20) ((t.mul t).mul t)).add (cLow.add cHigh))
  (tableExpr l).add ((tableExpr b).mul v)

private theorem mono_flat (i : Index) (z : ℤ) :
    flatten 149 (AddMonoidAlgebra.single i z) = C z * X^address 149 i := by
  rw [flatten_single, C_mul_X_pow_eq_monomial]

private theorem s_flat (z : ℤ) : flatten 149 (s3 z) = C z := by
  rw [s3, mono_flat, map_zero, pow_zero, mul_one]

private theorem m_flat (t : Index) : flatten 149 (m3 t) = X^address 149 t := by
  simp [m3, mono_flat]

attribute [local irreducible] tableExpr

private theorem equation_flattens_aux (u l b : Array ℤ) (m p q : Index) :
    flatten 149 (equationOf3 u l b m p q) = (equationExpr u l b m p q).poly := by
  simp only [equationOf3, cubicOf3, map_add, map_mul, s_flat, m_flat, mono_flat,
    a3, allInputTable, equationExpr, Expr.poly, scalar]

private theorem equation_flattens : flatten 149 rawEquation3 = rawFormula.poly := by
  have he : equationExpr centerArray lapArray betaArray (40,48,48) (60,72,71) (60,72,73)
      = rawFormula := rfl
  rw [← he]
  exact equation_flattens_aux _ _ _ _ _ _

private theorem carry_index (p : Index) (hp : p ∈ carryBox 149) :
    rawCoords (address 149 p) = p :=
  unaddress_address (by decide) p hp.1 hp.2

theorem center_rect : Rect rawCenter3 (40,48,48) := by
  apply arrayPoly_rect (by decide)
  intro p hp hne
  have hi : address 149 p < rawSlot 40 48 48 + 1 := by
    by_contra! h
    simp [centerArray, not_lt_of_ge h] at hne
  have h : (centerArray[address 149 p]?.getD 0) =
      if p.2.1 ≤ 48 ∧ p.2.2 ≤ 48 then
        centerInt ((p.1 : ℤ)-20) ((p.2.1 : ℤ)-24) ((p.2.2 : ℤ)-24)
      else 0 := by
    simp [centerArray, hi, carry_index p hp]
  rw [h] at hne
  have hnm : p.2.1 ≤ 48 ∧ p.2.2 ≤ 48 := by
    by_contra hcontra
    exact hne (ite_eq_right hcontra)
  refine ⟨?_,hnm.1,hnm.2⟩
  change p.2.1 + 149*(p.2.2 + 149*p.1) < 48 + 149*(48 + 149*40) + 1 at hi
  omega

theorem beta_rect : Rect rawBeta3 (0,4,4) := by
  apply arrayPoly_rect (by decide)
  intro p hp hne
  have hi : address 149 p < rawSlot 0 3 4 + 1 := by
    by_contra! h
    simp [betaArray, not_lt_of_ge h] at hne
  have h : (betaArray[address 149 p]?.getD 0) =
      if p.2.1 = 2 then
        if p.2.2 = 2 then 1300 else if p.2.2 = 0 ∨ p.2.2 = 4 then 6 else 0
      else if p.2.1 = 1 ∨ p.2.1 = 3 then
        if p.2.2 = 2 then -6 else if p.2.2 = 0 ∨ p.2.2 = 4 then 3 else 0
      else 0 := by simp [betaArray, hi, carry_index p hp]
  rw [h] at hne
  change p.2.1 + 149*(p.2.2 + 149*p.1) < 3 + 149*4 + 1 at hi
  have hk : p.1 ≤ 0 := by omega
  change p.1 ≤ 0 ∧ p.2.1 ≤ 4 ∧ p.2.2 ≤ 4
  refine ⟨hk,?_,by omega⟩
  by_contra! hgt
  rw [ite_eq_right (by omega : p.2.1 ≠ 2),
    ite_eq_right (by omega : ¬(p.2.1 = 1 ∨ p.2.1 = 3))] at hne
  exact hne rfl

private theorem lap_rect : Rect rawLap3 (120,148,148) := by
  apply arrayPoly_rect (by decide)
  intro p hp hne
  have hi : address 149 p < rawSlot 80 98 98 + 1 := by
    by_contra! h
    simp [lapArray, not_lt_of_ge h] at hne
  change p.2.1 + 149*(p.2.2 + 149*p.1) < 98 + 149*(98 + 149*80) + 1 at hi
  exact ⟨by omega, by exact Nat.le_of_lt_succ hp.1, by exact Nat.le_of_lt_succ hp.2⟩

private theorem table_rect : Rect rawTable3 (120,148,148) := by
  apply arrayPoly_rect (by decide)
  intro p hp hne
  have hi : address 149 p < 121*149*149 := by
    by_contra! h
    simp [rawArray, not_lt_of_ge h] at hne
  change p.2.1 + 149*(p.2.2 + 149*p.1) < 121*149*149 at hi
  exact ⟨by omega, by exact Nat.le_of_lt_succ hp.1, by exact Nat.le_of_lt_succ hp.2⟩

private theorem cubic_rect : Rect rawCubic3 (120,144,144) := by
  unfold rawCubic3 cubicOf3
  have hz (z : ℤ) : Rect (s3 z) (0,0,0) := Rect.single _ _
  have hm (i : Index) : Rect (m3 i) i := Rect.single _ _
  have hC := (hz (20*scale^2)).mul center_rect |>.mul (hm (40,48,48))
  have hc := (hz (-20)).mul ((center_rect.mul center_rect).mul center_rect)
  refine (hC.mono (by decide) (by decide) (by decide)).add ?_
  refine (hc.mono (by decide) (by decide) (by decide)).add ?_
  exact ((Rect.single (60,72,71) _).mono (by decide) (by decide) (by decide)).add
    ((Rect.single (60,72,73) _).mono (by decide) (by decide) (by decide))

private theorem polyEq_of_diff (f g : Expr)
    (h : (f.add (scalar (-1) g)).poly = 0) : f.poly = g.poly := by
  apply sub_eq_zero.mp
  simpa only [Expr.poly, scalar, map_neg, map_one, neg_mul, one_mul, sub_eq_add_neg] using h

private theorem compareBoxes {a b : Poly3}
    (ha : Rect a (120,148,148)) (hb : Rect b (120,148,148))
    (h : flatten 149 a = flatten 149 b) : a=b :=
  flatten_injOn 149 (by decide) (ha.carry (by decide) (by decide))
    (hb.carry (by decide) (by decide)) h

theorem raw_box_identity : rawEquation3 = rawTable3 := by
  have hmul : Rect (rawBeta3 * rawCubic3) (120,148,148) := beta_rect.mul cubic_rect
  have hrect : Rect (rawLap3 + rawBeta3 * rawCubic3) (120,148,148) := lap_rect.add hmul
  have he : rawEquation3 = rawLap3 + rawBeta3 * rawCubic3 := rfl
  have hf : flatten 149 rawTable3 = (tableExpr rawArray).poly := allInputTable 149 rawArray
  have hg := polyEq_of_diff rawFormula (tableExpr rawArray) raw_polynomial_identity
  have h := (equation_flattens.trans hg).trans hf.symm
  exact compareBoxes (he.symm ▸ hrect) table_rect h

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
