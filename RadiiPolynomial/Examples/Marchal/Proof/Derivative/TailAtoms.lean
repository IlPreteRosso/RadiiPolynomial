import RadiiPolynomial.Examples.Marchal.Proof.Center.FiniteSynthesis

/-! Time-frequency bounds for the returned action of a single multiplier
atom. These estimates retain the exact high-output divisor of each mode. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.ContinuationTail
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Complex (I)

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

def farProject : Family →L[ℂ] Family :=
  diagCLM (fun p => if 140<p.1.natAbs then 1 else 0) 1 (fun p => by split_ifs <;> simp)

def headProject : Family →L[ℂ] Family :=
  diagCLM (fun p => if p.1.natAbs≤70 then 1 else 0) 1 (fun p => by split_ifs <;> simp)

theorem farProject_single (p : ℤ×ℤ) (c : ℂ) :
    farProject (single p c) = if 140<p.1.natAbs then single p c else 0 := by
  rw [farProject,diagCLM_single]
  split_ifs <;> simp
  exact (single_smul p (0:ℂ)).trans (zero_smul _ _)

theorem headProject_single (p : ℤ×ℤ) (c : ℂ) :
    headProject (single p c) = if p.1.natAbs≤70 then single p c else 0 := by
  rw [headProject,diagCLM_single]
  split_ifs <;> simp
  exact (single_smul p (0:ℂ)).trans (zero_smul _ _)

theorem tailSymbol_exactNorm (k : ℤ) :
    ‖tailSymbol k‖ = if 70<k.natAbs then 1/(k.natAbs:ℝ) else 0 := by
  unfold tailSymbol
  split_ifs with h
  · rw [norm_inv,norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast,
      ←Int.cast_abs,←Nat.cast_natAbs,one_div]
  · simp

theorem tail_atom_exact (p q : ℤ×ℤ) (c : ℂ) :
    ‖tailDiag ((single p c : Family)*single q 1)‖ =
      ‖c‖*(timeWeight (p.1+q.1))*‖tailSymbol (p.1+q.1)‖ := by
  rw [single_mul_single,mul_one,tailDiag,diagCLM_single,norm_single,
    WeightedScalar.fiberTrivialization_weight]
  change ‖tailSymbol (p.1+q.1)*c‖*(timeWeight (p.1+q.1)*1) = _
  rw [norm_mul,mul_one]
  ring

def farDivisor (m : ℤ) : ℕ := max 71 (141-m.natAbs)

theorem natAbs_split (m k : ℤ) : k.natAbs ≤ (m+k).natAbs+m.natAbs := by
  have h := Int.natAbs_add_le (m+k) (-m)
  rw [show m+k+ -m = k by omega,Int.natAbs_neg] at h
  exact h

theorem farDivisor_le (m k : ℤ) (h₁ : 140<k.natAbs) (h₂ : 70<(m+k).natAbs) :
    farDivisor m ≤ (m+k).natAbs := by
  have h := natAbs_split m k
  unfold farDivisor
  exact max_le (by omega) (by omega)

theorem lp_norm_le_of_atoms {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (T : Family →L[ℂ] F) (C : ℝ) (hC : 0≤C)
    (h : ∀ p : ℤ×ℤ, ‖T (single p 1)‖ ≤ C*timeWeight p.1) : ‖T‖≤C := by
  let f : ℤ×ℤ → F := fun p => T (single p 1)
  have h' : ∀ p, ‖f p‖ ≤ C*FiberTrivialization.weight
      (E := WeightedScalar ℂ (prodWeight timeWeight parameterWeight)) p := by
    intro p
    rw [WeightedScalar.fiberTrivialization_weight]
    change ‖T (single p 1)‖ ≤ C*(timeWeight p.1*1)
    rw [mul_one]
    exact h p
  have he : T=liftCLM f C h' := by
    apply continuousLinearMap_ext
    intro q
    rw [liftCLM_single,one_smul]
  exact he ▸ norm_liftCLM_le f h' hC

def farReturnAtom (p : ℤ×ℤ) (c : ℂ) : Family →L[ℂ] Family :=
  tailDiag.comp ((mulLeftCLM (single p c : Family)).comp farProject)

theorem norm_farReturnAtom_le (p : ℤ×ℤ) (c : ℂ) :
    ‖farReturnAtom p c‖ ≤ ‖c‖*timeWeight p.1/(farDivisor p.1:ℝ) := by
  have hd : (0:ℝ)<(farDivisor p.1:ℝ) := by
    unfold farDivisor
    have h : 0 < max 71 (141-p.1.natAbs) := (by decide : 0<71).trans_le (le_max_left _ _)
    exact_mod_cast h
  have hp := PosWeight.weight_nonneg (w := timeWeight) p.1
  have hC := div_nonneg (mul_nonneg (norm_nonneg c) hp) hd.le
  apply lp_norm_le_of_atoms _ _ hC
  intro q
  have hqn := PosWeight.weight_nonneg (w := timeWeight) q.1
  simp only [farReturnAtom,ContinuousLinearMap.comp_apply,mulLeftCLM_apply,farProject_single]
  by_cases hq : 140<q.1.natAbs
  · rw [ite_eq_left hq,tail_atom_exact,tailSymbol_exactNorm]
    by_cases h : 70<(p.1+q.1).natAbs
    · rw [ite_eq_left h]
      have hden : (farDivisor p.1:ℝ)≤((p.1+q.1).natAbs:ℝ) := by
        exact_mod_cast farDivisor_le p.1 q.1 hq h
      have hwm : timeWeight (p.1+q.1)≤timeWeight p.1*timeWeight q.1 :=
        SubMulWeightBase.submul _ _
      have hratio := one_div_le_one_div_of_le hd hden
      calc
        _ ≤ (‖c‖*(timeWeight p.1*timeWeight q.1))*(1/(farDivisor p.1:ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hwm (norm_nonneg _)) hratio (by positivity)
            (mul_nonneg (norm_nonneg c) (mul_nonneg hp hqn))
        _ = _ := by ring
    · simp only [h,ite_false,mul_zero]
      exact mul_nonneg hC hqn
  · simp only [hq,ite_false,mul_zero,map_zero,norm_zero]
    exact mul_nonneg hC hqn

theorem far_head_atom_zero (p : ℤ×ℤ) (c : ℂ) (hp : p.1.natAbs≤70) :
    headProject.comp ((mulLeftCLM (single p c : Family)).comp farProject) = 0 := by
  apply continuousLinearMap_ext
  intro q
  simp only [ContinuousLinearMap.comp_apply,mulLeftCLM_apply,farProject_single,zero_apply]
  by_cases hq : 140<q.1.natAbs
  · rw [ite_eq_left hq,single_mul_single,mul_one,headProject_single]
    have hn : ¬(p.1+q.1).natAbs≤70 := by have hv:=natAbs_split p.1 q.1; omega
    exact ite_eq_right hn
  · simp [hq]

theorem norm_far_timeZero :
    ‖timeZero.toContinuousLinearMap.comp farProject‖ ≤ ((timeWeight 141)⁻¹) := by
  have h141 := PosWeight.weight_pos (w := timeWeight) (141:ℤ)
  apply lp_norm_le_of_atoms _ _ (inv_nonneg.mpr h141.le)
  intro p
  rw [ContinuousLinearMap.comp_apply,farProject_single]
  by_cases h : 140<p.1.natAbs
  · rw [ite_eq_left h]
    change ‖timeZero (single p (1:ℂ))‖ ≤ (timeWeight 141)⁻¹*timeWeight p.1
    rw [timeZero_single,norm_single,norm_one,one_mul,WeightedScalar.fiberTrivialization_weight]
    change 1 ≤ (timeWeight 141)⁻¹*timeWeight p.1
    have ht : timeWeight 141≤timeWeight p.1 := by
      simpa [timeWeight] using pow_le_pow_right₀ (Fact.out : (1:ℝ) ≤
        (RadiiPolynomial.Examples.Marchal.sourceWeight:ℝ)) (show (141:ℕ)≤p.1.natAbs by omega)
    have hv : (1:ℝ) ≤ timeWeight p.1/timeWeight 141 :=
      (le_div_iff₀ h141).mpr (by simpa only [one_mul] using ht)
    simpa only [div_eq_mul_inv,mul_comm] using hv
  · rw [ite_eq_right h,ContinuousAlgHom.coe_toContinuousLinearMap,map_zero,norm_zero]
    exact mul_nonneg (inv_nonneg.mpr h141.le) (PosWeight.weight_nonneg _)

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
