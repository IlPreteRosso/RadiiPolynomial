import RadiiPolynomial.Examples.Marchal.Proof.Center.RawRealization
import RadiiPolynomial.Examples.Marchal.Proof.Center.CenterState
import RadiiPolynomial.Examples.Marchal.Proof.Center.RoundedDelay

/-! Primitive coefficient operations at the actual regenerated centre. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.PackedGamma
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open RadiiPolynomial.Examples.Marchal
open RadiiPolynomial.PackedPolynomial.Rectangular
open Complex (I)

noncomputable section
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by change (1:ℝ) ≤ 11/10; norm_num⟩
theorem band_le (j : ℕ) : band j ≤ 70 := by unfold band; split_ifs <;> omega
private theorem twice_band_small (j : ℕ) : 2*band j<W := by
  have h := band_le j
  change 2*band j < 701
  omega

theorem xM_coeff (j : ℕ) (p : ℤ×ℤ) :
    toRealSeq (xM j).value p = if indexed (band j) 20 p then
      (scaleNat:ℂ)⁻¹ * gauss (center j p.1 p.2).1 (center j p.1 p.2).2 else 0 := by
  change toRealSeq ((centeredModel (band j) 20 80 (center j) (twice_band_small j)).value) p = _
  rw [centeredModel_coeff]
  have h : (scaleNat:ℂ) = (2:ℂ)^80 := by norm_num [scaleNat]
  simp only [h]

theorem derivM_coeff (j : ℕ) (p : ℤ×ℤ) :
    toRealSeq (derivM j).value p =
      (I*(p.1:ℂ)) * toRealSeq (xM j).value p := by
  rw [xM_coeff]
  change toRealSeq ((centeredModel (band j) 20 80 (fun k n =>
    let (a,b) := center j k n
    (-k*b,k*a)) (twice_band_small j)).value) p = _
  rw [centeredModel_coeff]
  split_ifs with hp
  · simp only [gauss,Int.cast_mul,Int.cast_neg]
    have h : (scaleNat:ℂ) = (2:ℂ)^80 := by norm_num [scaleNat]
    rw [h]
    linear_combination
      -(p.1:ℂ)*(↑(center j p.1 p.2).2)*((2:ℂ)^80)⁻¹*Complex.I_sq
  · simp

def derivSymbol (k : ℤ) : ℂ :=
  if k.natAbs ≤ 70 then I*(k:ℂ) else 0

theorem derivSymbol_le (k : ℤ) : ‖derivSymbol k‖ ≤ 70 := by
  unfold derivSymbol
  split_ifs with h
  · rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast,← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast h
  · norm_num

def finiteDeriv : Family →L[ℂ] Family :=
  diagCLM (fun p => derivSymbol p.1) 70 (fun p => derivSymbol_le p.1)

theorem norm_finiteDeriv_le : ‖finiteDeriv‖ ≤ 70 := norm_diagCLM_le _ _ _ (by norm_num)

theorem derivM_value (j : ℕ) : (derivM j).value = finiteDeriv (xM j).value := by
  apply ext_toRealSeq
  funext p
  rw [derivM_coeff, finiteDeriv, toRealSeq_diagCLM]
  by_cases h : p.1.natAbs ≤ 70
  · rw [derivSymbol,ite_eq_left h]
  · have hz : toRealSeq (xM j).value p = 0 := by
      rw [xM_coeff]
      apply ite_eq_right
      intro hh
      exact h (((indexed_iff_abs _ _ _).mp hh).1.trans (band_le j))
    simp [hz]

theorem timeReflect_coeff (f : Family) (p : ℤ×ℤ) :
    toRealSeq (timeReflect f) p = toRealSeq f (-p.1,p.2) := by
  let m : Family →L[ℂ] ℂ := (coeffCLM p).comp timeReflect.toContinuousLinearMap
  have h : m = coeffCLM (-p.1,p.2) := by
    apply continuousLinearMap_ext
    intro q
    change toRealSeq (timeReflect (single q (1:ℂ))) p = toRealSeq (single q (1:ℂ) : Family) (-p.1,p.2)
    unfold timeReflect
    rw [autMap_single,toRealSeq_single,toRealSeq_single]
    change (if p=(-q.1,q.2) then 1 else 0) = if (-p.1,p.2)=q then 1 else 0
    have e : p=(-q.1,q.2) ↔ (-p.1,p.2)=q := by
      rcases p with ⟨a,b⟩
      rcases q with ⟨c,d⟩
      simp only [Prod.mk.injEq]
      omega
    simp [e]
  exact DFunLike.congr_fun h f

theorem reflectM_value (j : ℕ) : (reflectM j).value = timeReflect (xM j).value := by
  apply ext_toRealSeq
  funext p
  rw [timeReflect_coeff,xM_coeff]
  change toRealSeq ((centeredModel (band j) 20 80 (fun k n => center j (-k) n)
    (twice_band_small j)).value) p = _
  rw [centeredModel_coeff]
  have h : indexed (band j) 20 p ↔ indexed (band j) 20 (-p.1,p.2) := by
    unfold indexed
    dsimp
    omega
  rw [if_congr h rfl rfl]
  have hs : (scaleNat:ℂ) = (2:ℂ)^80 := by norm_num [scaleNat]
  simp only [hs]

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
