import RadiiPolynomial.Examples.Marchal.Proof.Center.CenterModel
import RadiiPolynomial.Examples.Marchal.Proof.Family.SymmetrySpace

/-! Fixed coefficient center. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open RadiiPolynomial.PackedPolynomial.Rectangular
open scoped ENNReal

noncomputable section

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1 : ℝ) ≤ 11/10
  norm_num⟩

theorem centeredModel_coeff (k n bit : ℕ) (f : ℤ → ℤ → ℤ×ℤ) (hk : 2*k<W)
    (p : ℤ×ℤ) :
    toRealSeq ((centeredModel k n bit f hk).value) p =
      if indexed k n p then ((2:ℂ)^bit)⁻¹ * gauss (f p.1 p.2).1 (f p.1 p.2).2
      else 0 := by
  rw [Model.value,realize_coeff]
  change (if indexed k n p then _ else _) = _
  by_cases h : indexed k n p
  · rw [ite_eq_left h,ite_eq_left h]
    have h' : (-((k:ℤ)) ≤ p.1 ∧ p.1 ≤ (k:ℤ)) ∧ (-((n:ℤ)) ≤ p.2 ∧ p.2 ≤ (n:ℤ)) := h
    have hk' : (p.1+k).toNat < 2*k+1 := by omega
    have hn' : (p.2+n).toNat < 2*n+1 := by omega
    have hk₀ : (((p.1+k).toNat:ℕ):ℤ)-k = p.1 := by omega
    have hn₀ : (((p.2+n).toNat:ℕ):ℤ)-n = p.2 := by omega
    have hbox : (p.2+n).toNat<2*n+1 ∧ (p.1+k).toNat<2*k+1 := ⟨hn',hk'⟩
    simp only [valueCoeff, centeredModel, Meaning.leaf, centered, make, grid_coeff,
      ite_eq_left hbox, hk₀, hn₀,Nat.cast_pow,Nat.cast_ofNat]
  · simp [h]

def nominal (i : Fin 10) (p : ℤ×ℤ) : ℂ :=
  (scaleNat:ℂ)⁻¹ * gauss (center i.val p.1 p.2).1 (center i.val p.1 p.2).2

def regenerated : RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.State := fun i => (xM i.val).value

theorem regenerated_coeff (i : Fin 10) (p : ℤ×ℤ) :
    toRealSeq (regenerated i) p =
      if indexed 70 20 p then nominal i p else 0 := by
  have hs : 2 * band i.val < W := by unfold band; split_ifs <;> decide
  change toRealSeq ((centeredModel (band i.val) 20 80 (center i.val) hs).value) p = _
  rw [centeredModel_coeff]
  have hEq : (scaleNat:ℂ) = (2:ℂ)^80 := by norm_num [scaleNat]
  by_cases h : i.val < 3
  · by_cases hp : p.1=0
    · have hh : indexed (band i.val) 20 p ↔ indexed 70 20 p := by
        simp [indexed,band,h,hp]
      rw [if_congr hh rfl rfl]
      simp [nominal,hEq]
    · have hzero : nominal i p = 0 := by simp [nominal,center,h,hp,gauss]
      have hidx : ¬indexed (band i.val) 20 p := by
        simp [indexed,band,h]; omega
      rw [ite_eq_right hidx, hzero, ite_self]
  · simp [band,h,nominal,hEq]

def regeneratedAmbient : Ambient := WithLp.toLp 1 regenerated

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
