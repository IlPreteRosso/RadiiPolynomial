import RadiiPolynomial.Examples.Marchal.Proof.Center.FiniteRect
import RadiiPolynomial.Examples.Marchal.Proof.Family.FamilyResidual

/-! Realization of the bounded-support arithmetic in the actual Fourier–
Chebyshev Banach algebra. The normalization divides by the integer
denominator and inserts both signed Laurent offsets. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Polynomial
open Complex (I)
open scoped Polynomial

noncomputable section

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1 : ℝ) ≤ 11/10
  norm_num⟩

def atom (p : ℤ × ℤ) : Family := single p (1:ℂ)

@[simp] theorem atom_zero : atom 0 = 1 := one_eq_single_zero.symm

theorem atom_add (p q : ℤ×ℤ) : atom (p+q) = atom p * atom q := by
  simp [atom, single_mul_single]

theorem atom_pow (p : ℤ×ℤ) (k : ℕ) : atom p ^ k = atom (k • p) := by
  simp [atom, single_pow]

def Rmap : ℂ →+* Family := algebraMap ℂ Family

def evalTime : ℤ[X] →+* Family :=
  eval₂RingHom (Int.castRingHom Family) (atom (1,0))

def evalFamily : Biv →+* Family := eval₂RingHom evalTime (atom (0,1))

@[simp] theorem evalFamily_monomial (k n : ℕ) : evalFamily (monomial2 k n) = atom (k,n) := by
  simp only [evalFamily, evalTime, coe_eval₂RingHom, monomial2, eval₂_monomial, eval₂_X_pow]
  rw [atom_pow, atom_pow, ← atom_add]
  congr 1
  ext <;> simp

@[simp] theorem evalFamily_scalar (c : ℤ) : evalFamily (scalar c) = (c : Family) := by
  simp [scalar,evalFamily,evalTime]

def complexValue (re im : Biv) : Family := evalFamily re + Rmap I*evalFamily im

theorem complexValue_add {a b c d : Biv} :
    complexValue (a+c) (b+d) = complexValue a b + complexValue c d := by
  simp only [complexValue, map_add]
  ring

theorem complexValue_mul {a b c d : Biv} :
    complexValue (a*c+ -(b*d)) (a*d+b*c) = complexValue a b * complexValue c d := by
  have hi : Rmap I ^ 2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  simp only [complexValue,map_add,map_neg,map_mul]
  linear_combination -(evalFamily b*evalFamily d)*hi

theorem complexValue_scale (q : ℤ) (a b : Biv) :
    complexValue (scalar q*a) (scalar q*b) = Rmap (q:ℂ)*complexValue a b := by
  simp only [complexValue,map_mul,evalFamily_scalar,map_intCast]
  ring

theorem complexValue_shift (k n : ℕ) (a b : Biv) :
    complexValue (a*monomial2 k n) (b*monomial2 k n) =
      complexValue a b * atom (k,n) := by
  simp only [complexValue,map_mul,evalFamily_monomial]
  ring

def unitFor (k n den : ℕ) : Family :=
  Rmap ((den:ℂ)⁻¹) * atom (-(k:ℤ),-(n:ℤ))

def realize {r : Rect} (a : Meaning r) : Family :=
  unitFor r.k r.n r.den * complexValue a.re a.im

theorem realize_mul {r s : Rect} (a : Meaning r) (b : Meaning s) :
    realize (a.mul b) = realize a * realize b := by
  simp only [realize,Meaning.mul,Rect.mul,complexValue_mul,unitFor,
    Nat.cast_mul,Nat.cast_add,mul_inv_rev,map_mul]
  have ho : atom (-(r.k:ℤ),-(r.n:ℤ)) * atom (-(s.k:ℤ),-(s.n:ℤ)) =
      atom (-((r.k:ℤ)+(s.k:ℤ)), -((r.n:ℤ)+(s.n:ℤ))) := by
    rw [← atom_add]
    congr 1
    ext <;> simp [add_comm]
  rw [← ho]
  ring

theorem realize_scale {r : Rect} (a : Meaning r) (c : ℤ) :
    realize (a.scale c) = Rmap (c:ℂ)*realize a := by
  simp only [realize,Meaning.scale,Rect.scale,complexValue_scale]
  ring

theorem normalized_align {r : Rect} (a : Meaning r) {k n den : ℕ}
    (hk : r.k ≤ k) (hn : r.n ≤ n) (hd : r.den ∣ den) (hden : den ≠ 0) (hr : r.den ≠ 0) :
    unitFor k n den *
      complexValue (alignedComponent (den/r.den:ℕ) (k-r.k) (n-r.n) a.re)
        (alignedComponent (den/r.den:ℕ) (k-r.k) (n-r.n) a.im) =
      realize a := by
  have hd' : ((den/r.den:ℕ):ℂ)*(r.den:ℂ) = (den:ℂ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hden' : (den:ℂ) ≠ 0 := by exact_mod_cast hden
  have hr' : (r.den:ℂ) ≠ 0 := by exact_mod_cast hr
  have hs : (den:ℂ)⁻¹ * ((den/r.den:ℕ):ℂ) = (r.den:ℂ)⁻¹ := by
    field_simp [hden',hr']
    linear_combination hd'
  have ha : atom (-(k:ℤ),-(n:ℤ))*atom ((k-r.k:ℕ),(n-r.n:ℕ)) =
      atom (-(r.k:ℤ),-(r.n:ℤ)) := by
    rw [← atom_add]
    congr 1
    ext <;> simp [Nat.cast_sub hk,Nat.cast_sub hn] <;> ring
  simp only [alignedComponent, complexValue_shift,complexValue_scale,unitFor,realize,Int.cast_natCast]
  calc
    _ = (Rmap ((den:ℂ)⁻¹)*Rmap ((den/r.den:ℕ):ℂ))*
      (atom (-(k:ℤ),-(n:ℤ))*atom ((k-r.k:ℕ),(n-r.n:ℕ)))*complexValue a.re a.im := by ring
    _ = _ := by rw [← map_mul,hs,ha]

theorem realize_add {r s : Rect} (a : Meaning r) (b : Meaning s)
    (hr : r.den ≠ 0) (hs : s.den ≠ 0)
    (hd₁ : r.den ∣ max r.den s.den) (hd₂ : s.den ∣ max r.den s.den) :
    realize (a.add b) = realize a + realize b := by
  have hden : max r.den s.den ≠ 0 := by omega
  unfold realize
  simp only [Meaning.add,Rect.add,complexValue_add,mul_add]
  rw [normalized_align a (le_max_left _ _) (le_max_left _ _) hd₁ hden hr,
    normalized_align b (le_max_right _ _) (le_max_right _ _) hd₂ hden hs]
  rfl

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
