import RadiiPolynomial.Examples.Marchal.Proof.Derivative.RoundingTransfer
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadWitness
import RadiiPolynomial.Examples.Marchal.Proof.Center.ParamDecode

/-! Local coefficient and entry errors for the compact return grid. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Complex (I)
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem complexGrid_error (d : ℕ) (hd : 0<d) (u : ℤ×ℤ) :
    ‖gauss u.1 u.2/(d:ℂ) -
      gauss (roundComplex u d).1 (roundComplex u d).2/(returnGrid:ℂ)‖ ≤ 1/(returnGrid:ℝ) := by
  let a : ℝ := (u.1:ℝ)/(d:ℝ)-(quantize u.1 d:ℝ)/(returnGrid:ℝ)
  let b : ℝ := (u.2:ℝ)/(d:ℝ)-(quantize u.2 d:ℝ)/(returnGrid:ℝ)
  have h : gauss u.1 u.2/(d:ℂ) -
      gauss (roundComplex u d).1 (roundComplex u d).2/(returnGrid:ℂ) =
        (a:ℂ)+I*(b:ℂ) := by
    simp only [gauss,roundComplex,a,b]
    push_cast
    ring
  have h₁ : |a| ≤ 1/(2*(returnGrid:ℝ)) := oneAxis_roundGrid returnGrid d (by decide) hd u.1
  have h₂ : |b| ≤ 1/(2*(returnGrid:ℝ)) := oneAxis_roundGrid returnGrid d (by decide) hd u.2
  rw [h]
  calc
    _ ≤ ‖(a:ℂ)‖+‖I*(b:ℂ)‖ := norm_add_le _ _
    _ = |a|+|b| := by rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    _ ≤ 1/(2*(returnGrid:ℝ))+1/(2*(returnGrid:ℝ)) := add_le_add h₁ h₂
    _ = _ := by ring

theorem signed_param_entry_error (n : ℕ) (d : ℕ) (hd : 0<d)
    (a : ℤ → ℤ×ℤ) :
    ‖paramSynth n (fun j => gauss (a j).1 (a j).2/(d:ℂ)) -
      paramSynth n (fun j =>
        gauss (roundComplex (a j) d).1 (roundComplex (a j) d).2/(returnGrid:ℂ))‖ ≤
      (2*n+1:ℕ)/(returnGrid:ℝ) := by
  unfold paramSynth
  rw [←Finset.sum_sub_distrib]
  have hsum : (∑ _ ∈ Finset.range (2*n+1), 1/(returnGrid:ℝ))
      = (2*n+1:ℕ)/(returnGrid:ℝ) := by
    simp [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
  rw [← hsum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  let k : ℤ := (j:ℤ)-n
  let x := gauss (a k).1 (a k).2/(d:ℂ)
  let y := gauss (roundComplex (a k) d).1 (roundComplex (a k) d).2/(returnGrid:ℂ)
  change ‖(single k x:Parameters)-single k y‖ ≤ _
  rw [single_smul k x,single_smul k y,←sub_smul,←single_smul,norm_single,
    WeightedScalar.fiberTrivialization_weight]
  change ‖x-y‖*1 ≤ _
  rw [mul_one]
  exact complexGrid_error d hd (a k)

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
