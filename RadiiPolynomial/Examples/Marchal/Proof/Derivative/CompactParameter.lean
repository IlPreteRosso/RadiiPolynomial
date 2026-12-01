import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CompactEntryError
import RadiiPolynomial.Examples.Marchal.Proof.Center.SourceReturnSpec

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 200000

def compactParam (i j : Fin activeRows) : Parameters :=
  paramSynth 20 (fun n =>
    let z := roundComplex (roundMatCoeff i j n) scaleNat
    gauss z.1 z.2/(returnGrid:ℂ))

theorem roundParam_as_synth (i j : Fin activeRows) :
    roundParamEntry i j = paramSynth 20 (fun n =>
      let z := roundMatCoeff i j n
      gauss z.1 z.2/(scaleNat:ℂ)) := rfl

theorem compactParam_error (i j : Fin activeRows) :
    ‖compactParam i j-roundParamEntry i j‖≤41/(returnGrid:ℝ) := by
  rw [norm_sub_rev,roundParam_as_synth,compactParam]
  exact signed_param_entry_error 20 scaleNat (by decide) (roundMatCoeff i j)

def correctionMatrix : Matrix (Fin activeRows) (Fin activeRows) Parameters :=
  fun i j => (weightRatio i j:ℂ) • (compactParam i j-roundParamEntry i j)

abbrev inverseError : ℝ := 9/(2*10^9)

theorem correctionMatrix_cols (j : Fin activeRows) :
    ∑ i : Fin activeRows, ‖correctionMatrix i j‖ ≤ inverseError := by
  have hsum : (∑ _ : Fin activeRows, 1600*(41/(returnGrid:ℝ))) ≤ inverseError := by
    norm_num [inverseError,returnGrid,activeRows,nsmul_eq_mul]
  refine le_trans ?_ hsum
  apply Finset.sum_le_sum
  intro i _
  unfold correctionMatrix
  rw [norm_smul,←Complex.ofReal_ratCast, Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by exact_mod_cast weightRatio_nonneg i j)]
  exact mul_le_mul (by exact_mod_cast weightRatio_le i j) (compactParam_error i j)
    (norm_nonneg _) (by norm_num)


end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
