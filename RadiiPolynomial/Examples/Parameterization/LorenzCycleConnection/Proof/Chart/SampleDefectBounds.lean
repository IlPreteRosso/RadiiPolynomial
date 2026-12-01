import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadReturn

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.LayerField

/-! Passing the center's three bounds to the actual Fourier
homological equation at the validated cycle. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial RadiiPolynomial.lpOneAlg

def eulerOf (ν : PosReal) : Stage ν→L[ℂ] WeakStage ν :=
  (weakEuler ν).comp (flatEquiv ν).toContinuousLinearEquiv.toContinuousLinearMap

private theorem returned_homological_split (ν : PosReal) (ω ell : ℝ) (n : ℕ)
    (B : Stage ν→L[ℂ]Stage ν) (P : WeakStage ν→L[ℂ]Stage ν) :
    P.comp (weakHomological ν ω ell n B)=
      (ω:ℂ) • (P.comp (eulerOf ν)) +
      ((n:ℂ)*(ell:ℂ)) • (P.comp (forcingWeak ν)) -
      (P.comp (forcingWeak ν)).comp B := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [weakHomological,eulerOf,forcingWeak,ContinuousLinearMap.comp_apply,
    _root_.smul_apply,_root_.add_apply,_root_.sub_apply,map_add,map_sub,map_smul]

/-- This uses exactly the ball's width, the forcing norm and the norm
of the already returned Fourier derivative. -/
theorem perturb_defect (ν : PosReal) [Fact (1≤(ν:ℝ))] (ω ω₀ ell ell₀ : ℝ)
    (n : ℕ) (a b : Stage ν) (P : WeakStage ν→L[ℂ]Stage ν)
    (q g d r : ℝ)
    (hq : ‖1-P.comp (weakHomological ν ω₀ ell₀ n (linearization ν b))‖≤q)
    (hg : ‖P.comp (forcingWeak ν)‖≤g) (hd : ‖P.comp (eulerOf ν)‖≤d)
    (hω : |ω-ω₀|≤r) (hRate : |ell-ell₀|≤r) (hA : ‖a-b‖≤r) :
    ‖1-P.comp (weakHomological ν ω ell n (linearization ν a))‖ ≤ q+r*(d+(n+2:ℕ)*g) := by
  let A := P.comp (forcingWeak ν)
  let D := P.comp (eulerOf ν)
  let H := (1:Stage ν→L[ℂ]Stage ν)-P.comp (weakHomological ν ω₀ ell₀ n (linearization ν b))
  have hx : (1:Stage ν→L[ℂ]Stage ν)-P.comp (weakHomological ν ω ell n (linearization ν a)) =
    H - ((ω-ω₀:ℝ):ℂ) • D - (((n:ℝ)*(ell-ell₀):ℝ):ℂ) • A +
      A.comp (linearization ν a-linearization ν b) := by
    simp only [H,A,D,returned_homological_split,ContinuousLinearMap.comp_sub,Complex.ofReal_mul,
      Complex.ofReal_natCast,Complex.ofReal_sub,mul_sub]
    module
  have hmat : ‖A.comp (linearization ν a-linearization ν b)‖ ≤ g*(2*r) := by
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hg ((linearization_sub_bound ν a b).trans
        (mul_le_mul_of_nonneg_left hA (by norm_num))) (norm_nonneg _) ((norm_nonneg _).trans hg))
  have hω' : ‖((ω-ω₀:ℝ):ℂ) • D‖≤r*d := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hω hd (norm_nonneg _) ((abs_nonneg _).trans hω)
  have hRate' : ‖(((n:ℝ)*(ell-ell₀):ℝ):ℂ) • A‖≤(n:ℝ)*r*g := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hRate (Nat.cast_nonneg _)) hg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans hRate))
  rw [hx]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hq hω')) hRate'))
    hmat).trans_eq ?_)
  push_cast
  ring

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
