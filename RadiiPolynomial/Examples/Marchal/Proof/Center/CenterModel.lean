import RadiiPolynomial.Examples.Marchal.Proof.Center.BivSum

/-! Coefficient model of the exact dyadic centre. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.PackedGamma RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open RadiiPolynomial.PackedPolynomial
open Polynomial

set_option exponentiation.threshold 1024
noncomputable section

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1 : ℝ) ≤ 11/10
  norm_num⟩

structure Model (r : Rect) where
  data : Meaning r
  bits : ℕ
  den_eq : r.den = 2^bits

theorem Model.den_ne {r : Rect} (a : Model r) : r.den ≠ 0 := by
  rw [a.den_eq]
  positivity

private theorem pow_max (i j : ℕ) : max (2^i : ℕ) (2^j) = 2^max i j := by
  rcases le_total i j with h | h
  · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_right (by decide) h)]
  · rw [max_eq_left h, max_eq_left (Nat.pow_le_pow_right (by decide) h)]

def Model.add {r s : Rect} (a : Model r) (b : Model s) : Model (r.add s) :=
  ⟨a.data.add b.data, max a.bits b.bits, by
    simp only [Rect.add, a.den_eq,b.den_eq,pow_max]⟩

def Model.mul {r s : Rect} (a : Model r) (b : Model s) : Model (r.mul s) :=
  ⟨a.data.mul b.data, a.bits+b.bits, by simp only [Rect.mul,a.den_eq,b.den_eq,pow_add]⟩

def Model.scale {r : Rect} (a : Model r) (c : ℤ) : Model (r.scale c) :=
  ⟨a.data.scale c, a.bits,a.den_eq⟩

def Model.value {r : Rect} (a : Model r) : Family := realize a.data

@[simp] theorem Model.value_add {r s : Rect} (a : Model r) (b : Model s) :
    (a.add b).value = a.value+b.value := by
  unfold Model.value
  simp only [Model.add]
  apply realize_add _ _ a.den_ne b.den_ne
  · rw [a.den_eq,b.den_eq,pow_max]
    exact Nat.pow_dvd_pow _ (le_max_left _ _)
  · rw [a.den_eq,b.den_eq,pow_max]
    exact Nat.pow_dvd_pow _ (le_max_right _ _)

@[simp] theorem Model.value_mul {r s : Rect} (a : Model r) (b : Model s) :
    (a.mul b).value = a.value*b.value := realize_mul _ _

@[simp] theorem Model.value_scale {r : Rect} (a : Model r) (c : ℤ) :
    (a.scale c).value = Rmap (c:ℂ)*a.value := realize_scale _ _

def centeredModel (k n bit : ℕ) (f : ℤ → ℤ → ℤ×ℤ) (hk : 2*k<W) :
    Model (centered k n (2^bit) f) :=
  ⟨Meaning.leaf k n _ (fun i j => f (i-k) (j-n)) hk,bit,rfl⟩

private theorem band_small (j : ℕ) : 2*band j<W := by
  unfold band
  split_ifs <;> decide

def xM (j : ℕ) : Model (x j) := centeredModel (band j) 20 80 (center j) (band_small j)

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
