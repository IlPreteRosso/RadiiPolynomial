import RadiiPolynomial.Examples.Marchal.Proof.Derivative.NearLayoutSound

/-! The real Fourier phases in the archived head coordinates. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open Complex (I)

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

def phaseInTable (j : Fin 10) : ℂ := if isSine j then I else 1

theorem norm_phaseInTable (j : Fin 10) : ‖phaseInTable j‖=1 := by
  unfold phaseInTable
  split_ifs <;> simp

theorem layout_sine_positive :
    ∀ i : Fin activeRows, isSine (headRow i).1=true → 0<(headRow i).2 := by native_decide

theorem phaseInTable_analysis (i : Fin activeRows) :
    analysisPhase (headRow i).1 (headRow i).2=phaseInTable (headRow i).1 := by
  rcases hi : headRow i with ⟨l,k⟩
  unfold analysisPhase phaseInTable
  by_cases hh : isSine l=true
  · have hk : 0<k := by
      have h := layout_sine_positive i (by simpa only [hi] using hh)
      rw [hi] at h
      exact h
    simp [show sineLane l=isSine l by rfl,hh,not_lt_of_ge hk.le]
  · simp [show sineLane l=isSine l by rfl,hh]

theorem phaseInTable_reflected (i : Fin activeRows) :
    analysisPhase (headRow i).1 (-(headRow i).2) =
      reflectionSign (headRow i).1 * phaseInTable (headRow i).1 := by
  rcases hi : headRow i with ⟨l,k⟩
  have hsine := layout_sine_positive i
  rw [hi] at hsine
  by_cases hs : isSine l=true
  · have hp : 0<k := hsine hs
    have hn : -k<0 := neg_lt_zero.mpr hp
    have hf : l=4∨l=6∨l=8 := of_decide_eq_true hs
    simp only [analysisPhase,phaseInTable,show sineLane l=isSine l by rfl,hs,hf,
      reflectionSign,hn,ite_true,neg_one_mul]
  · have hf : ¬(l=4∨l=6∨l=8) := fun hn => hs (decide_eq_true hn)
    simp [analysisPhase,phaseInTable,show sineLane l=isSine l by rfl,hs,hf,reflectionSign]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
