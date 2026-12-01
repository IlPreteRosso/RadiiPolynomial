import RadiiPolynomial.Examples.Marchal.Proof.Center.FiniteSynthesis
import RadiiPolynomial.Examples.Marchal.Proof.Center.TypedTail
import RadiiPolynomial.Examples.Marchal.Proof.Signed.ResidualPerturbation

/-! Norm budgets for the primitive input rows of the two residuals,
computed from the regenerated Fourier–Chebyshev centre. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.ResidualPerturbation
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators
open Complex (I)

set_option maxRecDepth 4096

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

local instance : NormalizedWeight (prodWeight timeWeight parameterWeight) where
  weight_zero := by simp [prodWeight,timeWeight,parameterWeight,unitWeight]


def actualCenterCost (j : Fin 10) : ℚ :=
  let k := band j.val
  ∑ b ∈ Finset.range 41, ∑ a ∈ Finset.range (2*k+1),
    let p := signedIndex k 20 a b
    let c := center j.val p.1 p.2
    (11/10:ℚ)^p.1.natAbs*(c.1.natAbs+c.2.natAbs)/(scaleNat:ℚ)

theorem actualCenterCost_le : ∀ j : Fin 10, actualCenterCost j ≤ 13/5 := by native_decide

noncomputable section

theorem norm_regenerated_le (j : Fin 10) : ‖regenerated j‖ ≤ 13/5 := by
  rw [regenerated_synthesis,rectangle]
  have h : (actualCenterCost j:ℝ) ≤ ((13/5:ℚ):ℝ) := Rat.cast_le.mpr (actualCenterCost_le j)
  push_cast at h
  refine le_trans ?_ h
  unfold actualCenterCost
  simp only [show 2*(20:ℕ)+1=41 by decide,Rat.cast_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  let p := signedIndex (band j.val) 20 a b
  let z := center j.val p.1 p.2
  change ‖(single p (nominal j p) : Family)‖ ≤
    (↑((11/10:ℚ)^p.1.natAbs*(z.1.natAbs+z.2.natAbs)/(scaleNat:ℚ)):ℝ)
  rw [norm_single,WeightedScalar.fiberTrivialization_weight]
  change ‖nominal j p‖ * ((11/10:ℝ)^p.1.natAbs*1) ≤ _
  rw [mul_one, nominal, norm_mul,norm_inv,show ‖(scaleNat:ℂ)‖=(scaleNat:ℝ) by simp]
  push_cast
  have hp : 0 ≤ (11/10:ℝ)^p.1.natAbs := by positivity
  have hs : 0 ≤ (scaleNat:ℝ)⁻¹ := by positivity
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_gauss_le z.1 z.2) hs) hp).trans ?_
  rw [div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem norm_reflect_le (f : Family) : ‖timeReflect f‖ ≤ ‖f‖ := by
  unfold timeReflect autMap
  calc
    _ ≤ (1:ℝ)*‖f‖ := norm_liftAlgHom_apply_le _ _ _ _ _ f
    _ = _ := one_mul _

theorem norm_mean_le (f : Family) : ‖timeMean f‖ ≤ ‖f‖ := by
  have h : ‖timeMean‖ ≤ 1 := by
    unfold timeMean
    apply norm_diagCLM_le
    positivity
  exact (timeMean.le_of_opNorm_le h f).trans_eq (one_mul _)

theorem norm_omega_le : ‖RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega‖ ≤ 1 := by
  unfold RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega
  have h (n : ℤ) : ‖(single (0,n) (1:ℂ) : Family)‖=1 := by
    rw [norm_single,WeightedScalar.fiberTrivialization_weight,norm_one,one_mul]
    change (11/10:ℝ)^0*1=1
    norm_num
  have h₀ : ‖(1/2:ℂ) • (1:Family)‖ = 1/2 := by
    rw [norm_smul,norm_one,mul_one,norm_div,norm_one]
    norm_num
  have h₁ : ‖(1/4:ℂ) • ((single (0,1) (1:ℂ) : Family)+single (0,-1) 1)‖ ≤ 1/2 := by
    rw [norm_smul,norm_div,norm_one]
    have hh := norm_add_le (single (0,1) (1:ℂ) : Family) (single (0,-1) 1)
    rw [h,h] at hh
    norm_num
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (by norm_num)
  exact ((norm_sub_le _ _).trans (add_le_add h₀.le h₁)).trans (by norm_num)

/-- Radius for the analytic transfer. The two residuals use the same
actual regenerated centre and differ only in delay phases. -/
abbrev dY : ℝ := 31/10^16

theorem dY_nonneg : 0 ≤ dY := by norm_num

theorem norm_regenerated_le_three (j) : ‖regenerated j‖ ≤ 3 :=
  (norm_regenerated_le j).trans (by norm_num)

theorem scalarPair {x : Family} {M : ℝ} (h : ‖x‖ ≤ M) :
    PairBound x x dY M 1 := ⟨h,h,by simpa using dY_nonneg⟩

theorem centerPair (j) : PairBound (regenerated j) (regenerated j) dY 3 1 :=
  scalarPair (norm_regenerated_le_three j)

theorem reflectPair (j) :
    PairBound (timeReflect (regenerated j)) (timeReflect (regenerated j)) dY 3 1 :=
  scalarPair ((norm_reflect_le _).trans (norm_regenerated_le_three j))

theorem derivPair (j) :
    PairBound (finiteDeriv (regenerated j)) (finiteDeriv (regenerated j)) dY 210 70 := by
  have h := (finiteDeriv.le_of_opNorm_le norm_finiteDeriv_le (regenerated j)).trans
    (mul_le_mul_of_nonneg_left (norm_regenerated_le_three j) (by norm_num))
  refine ⟨h.trans (by norm_num),h.trans (by norm_num),?_⟩
  simpa using mul_nonneg (by norm_num : (0:ℝ)≤70) dY_nonneg

theorem delayPair (s : ℤ) (j : Fin 10) :
    PairBound (exactDelta s (regenerated j)) (roundedDelta s (regenerated j)) dY 6 2 := by
  have h1 := (exactDelta s).le_of_opNorm_le (norm_exactDelta_le s) (regenerated j)
  have h2 := (roundedDelta s).le_of_opNorm_le (norm_roundedDelta_le s) (regenerated j)
  have h3 := mul_le_mul_of_nonneg_left (norm_regenerated_le_three j) (by norm_num : (0:ℝ)≤2)
  refine ⟨h1.trans (h3.trans (by norm_num)),h2.trans (h3.trans (by norm_num)),?_⟩
  change ‖(exactDelta s-roundedDelta s) (regenerated j)‖ ≤ _
  exact ((exactDelta s-roundedDelta s).le_of_opNorm_le (norm_delta_diff_le s) _).trans
    ((mul_le_mul_of_nonneg_left (norm_regenerated_le_three j) delayError_nonneg).trans
      (by norm_num [delayError,dY,scaleNat]))

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
