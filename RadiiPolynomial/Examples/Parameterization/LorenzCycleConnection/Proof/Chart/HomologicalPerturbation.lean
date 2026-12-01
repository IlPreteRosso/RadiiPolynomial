import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartRecurrence

/-! The degree-aware perturbation from a reference cycle and
frequency to the actual homological equation. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
open RadiiPolynomial RadiiPolynomial.lpOneAlg
variable (ν : PosReal) [Fact (1≤(ν:ℝ))]

def CoeffDerivative (p d : Stage ν) : Prop :=
  ∀ i k, coeff d i k=Complex.I*(k:ℂ)*coeff p i k

private theorem coeff_add' (x y : Stage ν) (i : Fin 3) (k : ℤ) :
    coeff (x+y) i k=coeff x i k+coeff y i k := by
  simp [coeff,PiLp.add_apply,toRealSeq_add,Pi.add_apply]

private theorem coeff_sub' (x y : Stage ν) (i : Fin 3) (k : ℤ) :
    coeff (x-y) i k=coeff x i k-coeff y i k := by
  simp [coeff,PiLp.sub_apply,toRealSeq_sub,Pi.sub_apply]

private theorem coeff_smul' (a : ℂ) (x : Stage ν) (i : Fin 3) (k : ℤ) :
    coeff (a • x) i k=a*coeff x i k := by
  rw [coeff,PiLp.smul_apply,toRealSeq_smul,Pi.smul_apply,smul_eq_mul]
  rfl

def referenceChange (a b c d : Stage ν) (ω ω₀ ell ell₀ : ℝ) (n : ℕ) : Stage ν :=
  ((ω-ω₀:ℝ):ℂ) • d + (((n:ℝ)*(ell-ell₀):ℝ):ℂ) • c +
    (linearization ν b-linearization ν a) c

/-- The actual returned correction keeps the reference Fourier
derivative in the frequency perturbation. -/
theorem coefficient_correction
    (a b p c d f g : Stage ν) (ω ω₀ ell ell₀ : ℝ) (n : ℕ)
    (hp : HomologicalEq ω ell n (linearization ν a) p f)
    (hc : HomologicalEq ω₀ ell₀ n (linearization ν b) c g)
    (hd : CoeffDerivative ν c d) :
    HomologicalEq ω ell n (linearization ν a) (p-c)
      (f-g-referenceChange ν a b c d ω ω₀ ell ell₀ n) := by
  intro i k
  have hp' := hp i k
  have hc' := hc i k
  unfold referenceChange
  simp only [coeff_add',coeff_sub',coeff_smul',_root_.sub_apply, map_sub,hd i k,
    denominator,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast] at hp' hc' ⊢
  linear_combination hp'-hc'

theorem reference_change_bound
    (a b c d : Stage ν) (ω ω₀ ell ell₀ : ℝ) (n : ℕ) {r : ℝ}
    (hω : |ω-ω₀|≤r) (hell : |ell-ell₀|≤r) (hA : ‖a-b‖≤r) :
    ‖referenceChange ν a b c d ω ω₀ ell ell₀ n‖≤r*(‖d‖+(n+2:ℕ)*‖c‖) := by
  unfold referenceChange
  have hlin : ‖(linearization ν b-linearization ν a) c‖≤2*r*‖c‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (linearization_sub_bound ν b a).trans
    rw [norm_sub_rev]
    linarith
  have h1 : ‖((ω-ω₀:ℝ):ℂ) • d‖≤r*‖d‖ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
  have h2 : ‖(((n:ℝ)*(ell-ell₀):ℝ):ℂ) • c‖≤(n:ℝ)*r*‖c‖ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hell (Nat.cast_nonneg n)) (norm_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h1 h2)) hlin).trans_eq ?_)
  push_cast
  ring

/-- Returned correction for one order of the chart. The first term
is the full signed preconditioning-independent residual at the reference. -/
theorem homological_error_bound
    (a b p c d u v e : Stage ν) (ω ω₀ ell ell₀ : ℝ) (n : ℕ)
    (R : Stage ν→L[ℂ]Stage ν) (H r : ℝ)
    (hR : ‖R‖≤H) (he : ∀ x f, HomologicalEq ω ell n (linearization ν a) x f → x=R f)
    (hp : HomologicalEq ω ell n (linearization ν a) p u)
    (hc : HomologicalEq ω₀ ell₀ n (linearization ν b) c (v+e))
    (hd : CoeffDerivative ν c d)
    (hω : |ω-ω₀|≤r) (hell : |ell-ell₀|≤r) (hA : ‖a-b‖≤r) :
    ‖p-c‖ ≤ H*(‖e‖+r*(‖d‖+(n+2:ℕ)*‖c‖)+‖u-v‖) := by
  let z := referenceChange ν a b c d ω ω₀ ell ell₀ n
  have hx := he _ _ (coefficient_correction ν a b p c d u (v+e) ω ω₀ ell ell₀ n hp hc hd)
  change p-c=R (u-(v+e)-z) at hx
  have hnorm := (ContinuousLinearMap.le_opNorm R (u-(v+e)-z)).trans
    (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  rw [hx]
  apply hnorm.trans
  apply mul_le_mul_of_nonneg_left _ ((norm_nonneg _).trans hR)
  rw [show u-(v+e)-z=(u-v)+(-e)+(-z) by abel]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_neg,norm_neg]
  linarith [reference_change_bound ν a b c d ω ω₀ ell ell₀ n hω hell hA]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
