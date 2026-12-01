import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CenterFibreReadback
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-! An even parameter lane evaluates as its finite Chebyshev sum. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal
open Polynomial.Chebyshev
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem paramSynth_even_pair (N : ℕ) (f : ℤ→ℂ)
    (hEven : ∀ n : ℤ, n.natAbs ≤ N → f (-n)=f n) :
    paramSynth N f=(single 0 (f 0):Parameters)+
      ∑ m ∈ Finset.Icc (1:ℤ) (N:ℤ), (single m (f m)+single (-m) (f m)) := by
  apply ext_toRealSeq
  funext n
  rw [paramSynth_coeff,toRealSeq_add,Pi.add_apply,toRealSeq_single,toRealSeq_finset_sum]
  simp only [toRealSeq_add,Pi.add_apply,toRealSeq_single]
  by_cases h0 : n=0
  · subst n
    rw [ite_eq_left (by simp)]
    have hh : (∑ m ∈ Finset.Icc (1:ℤ) (N:ℤ),
        ((if (0:ℤ)=m then f m else 0)+(if (0:ℤ)= -m then f m else 0)))=0 := by
      apply Finset.sum_eq_zero
      intro m hm
      have hm' := Finset.mem_Icc.mp hm
      simp [show (0:ℤ)≠m by omega,show (0:ℤ)≠ -m by omega]
    simp only [ite_true,hh,add_zero]
  · rw [ite_eq_right h0,zero_add]
    by_cases hN : n.natAbs ≤ N
    · rw [ite_eq_left hN]
      let m₀ : ℤ := n.natAbs
      have hChoice : n=m₀∨n= -m₀ := by
        dsimp [m₀]
        omega
      have hmem : m₀∈Finset.Icc (1:ℤ) (N:ℤ) := by
        apply Finset.mem_Icc.mpr
        dsimp [m₀]
        omega
      rw [Finset.sum_eq_single m₀]
      · rcases hChoice with hPos|hNeg
        · have hNeg' : n≠ -m₀ := by omega
          rw [ite_eq_left hPos,ite_eq_right hNeg',add_zero,hPos]
        · have hPos' : n≠m₀ := by omega
          have hEven' : f n=f m₀ := by
            rw [hNeg]
            apply hEven
            exact hN
          rw [ite_eq_right hPos',ite_eq_left hNeg,zero_add,hEven']
      · intro m hm hneq
        have hm' := Finset.mem_Icc.mp hm
        have hneq1 : n≠m := by omega
        have hneq2 : n≠ -m := by omega
        simp [hneq1,hneq2]
      · intro h
        exact (h hmem).elim
    · rw [ite_eq_right hN]
      symm
      apply Finset.sum_eq_zero
      intro m hm
      have hm' := Finset.mem_Icc.mp hm
      simp [show n≠m by omega,show n≠ -m by omega]

theorem parameterValue_even_cheb (θ : ℝ) (N : ℕ) (f : ℤ→ℂ)
    (hEven : ∀ n : ℤ, n.natAbs ≤ N → f (-n)=f n) :
    parameterValue θ (paramSynth N f) =
      f 0+∑ m ∈ Finset.Icc (1:ℤ) (N:ℤ),
        2*f m*(T ℂ m).eval (Real.cos θ:ℂ) := by
  rw [paramSynth_even_pair N f hEven,map_add,parameterValue_single,map_sum]
  have h0 : phase θ 0=1 := by simp [phase]
  rw [h0,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [map_add,parameterValue_single,parameterValue_single,Complex.ofReal_cos,T_complex_cos]
  have hPhase : phase θ m+phase θ (-m)=2*Complex.cos ((m:ℂ)*(θ:ℂ)) := by
    unfold phase Complex.cos
    push_cast
    have he : ((-(m:ℂ))*(θ:ℂ)*Complex.I)= -((m:ℂ)*(θ:ℂ)*Complex.I) := by ring
    rw [he]
    ring
  rw [←mul_add,hPhase]
  ring

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
