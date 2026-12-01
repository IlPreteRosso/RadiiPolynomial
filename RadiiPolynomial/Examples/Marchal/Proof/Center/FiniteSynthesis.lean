import RadiiPolynomial.Examples.Marchal.Proof.Center.FiniteDelay
import RadiiPolynomial.Examples.Marchal.Proof.Center.HeadAtRaw

/-! Exact finite coefficient synthesis, and the literal observation at time
zero. The parameter Laurent coordinate retains its full range. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.PackedGamma
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators
open Complex (I)

noncomputable section
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

def rectangle (k n : ℕ) (f : ℤ×ℤ → ℂ) : Family :=
  ∑ j ∈ Finset.range (2*n+1), ∑ i ∈ Finset.range (2*k+1),
    single (signedIndex k n i j) (f (signedIndex k n i j))

theorem rectangle_coeff (k n : ℕ) (f : ℤ×ℤ → ℂ) (p : ℤ×ℤ) :
    toRealSeq (rectangle k n f) p = if indexed k n p then f p else 0 := by
  unfold rectangle
  rw [single_sum_coeff]
  split_ifs with h
  · congr 1
    have hh : (-((k:ℤ)) ≤ p.1 ∧ p.1 ≤ k) ∧ (-((n:ℤ)) ≤ p.2 ∧ p.2≤n) := h
    unfold signedIndex
    apply Prod.ext <;> dsimp <;> omega
  · rfl

theorem regenerated_synthesis (j : Fin 10) :
    regenerated j = rectangle (band j.val) 20 (nominal j) := by
  apply ext_toRealSeq
  funext p
  change toRealSeq (xM j.val).value p = _
  rw [xM_coeff,rectangle_coeff]
  rfl

theorem timeZero_single (p : ℤ×ℤ) (a : ℂ) :
    timeZero (single p a : Family) = (single p.2 a : Parameters) := by
  rw [single_smul p a, single_smul p.2 a, map_smul]
  unfold timeZero
  rw [liftAlgHom_single]

theorem atTimeZero_single (p : ℤ×ℤ) (a : ℂ) :
    atTimeZero (single p a : Family) = single (0,p.2) a := by
  unfold atTimeZero
  rw [timeZero_single, single_smul p.2 a, map_smul, embSnd_single, ← single_smul]

theorem timeZero_rectangle (k n : ℕ) (f : ℤ×ℤ → ℂ) :
    timeZero (rectangle k n f) =
      paramSynth n (fun b => ∑ a ∈ Finset.range (2*k+1), f ((a:ℤ)-k,b)) := by
  unfold rectangle paramSynth
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum]
  simp_rw [timeZero_single]
  change (∑ a ∈ Finset.range (2*k+1), single ((j:ℤ)-n) (f ((a:ℤ)-k,(j:ℤ)-n)) : Parameters) =
    single ((j:ℤ)-n) (∑ a ∈ Finset.range (2*k+1), f ((a:ℤ)-k,(j:ℤ)-n))
  calc
    _ = ∑ a ∈ Finset.range (2*k+1),
        f ((a:ℤ)-k,(j:ℤ)-n) • (single ((j:ℤ)-n) (1:ℂ) : Parameters) :=
      Finset.sum_congr rfl (fun _ _ => single_smul _ _)
    _ = _ := by rw [← Finset.sum_smul,← single_smul]

theorem diag_rectangle (k n : ℕ) (f : ℤ×ℤ → ℂ) (a : (ℤ×ℤ) → ℂ) (C : ℝ)
    (hC : ∀ p, ‖a p‖ ≤ C) :
    diagCLM a C hC (rectangle k n f) = rectangle k n (fun p => a p * f p) := by
  unfold rectangle
  simp_rw [map_sum,diagCLM_single]

theorem norm_timeZero_le (f : Family) : ‖timeZero f‖ ≤ ‖f‖ := by
  unfold timeZero
  calc
    _ ≤ (1:ℝ)*‖f‖ := norm_liftAlgHom_apply_le _ _ _ _ _ f
    _ = _ := one_mul _

theorem norm_atTimeZero_le (f : Family) : ‖atTimeZero f‖ ≤ ‖f‖ := by
  unfold atTimeZero
  have h : ‖embSnd timeWeight parameterWeight (timeZero f)‖ ≤ ‖timeZero f‖ := by
    unfold embSnd
    calc
      _ ≤ timeWeight 0 * ‖timeZero f‖ := norm_liftAlgHom_apply_le _ _ _ _ _ (timeZero f)
      _ = _ := by simp [timeWeight]
  exact h.trans (norm_timeZero_le f)

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
