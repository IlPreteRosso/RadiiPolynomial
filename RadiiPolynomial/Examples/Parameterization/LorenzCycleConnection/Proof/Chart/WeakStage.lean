import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.FlatStage

/-! A weak Fourier residual precedes the returned strong operator.
The weak weight absorbs exactly one Fourier derivative. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
open RadiiPolynomial RadiiPolynomial.lpOneAlg

def degree (p : Fin 3×ℤ) : ℝ := max 1 |(p.2:ℝ)|
def weakWeight (ν : PosReal) (p : Fin 3×ℤ) : ℝ := flatWeight ν p/degree p
instance (ν : PosReal) : PosWeight (weakWeight ν) :=
  ⟨fun _p=>div_pos (pow_pos ν.coe_pos _) (lt_of_lt_of_le zero_lt_one (le_max_left ..))⟩

abbrev WeakStage (ν : PosReal) :=
  lpOneAlg (Fin 3×ℤ) (WeightedScalar ℂ (weakWeight ν))

def embedWeak (ν : PosReal) : FlatStage ν→L[ℂ] WeakStage ν :=
  liftCLM (fun p=>single p (1:ℂ)) 1 fun p=>by
    rw [norm_single,WeightedScalar.fiberTrivialization_weight,WeightedScalar.fiberTrivialization_weight,
      norm_one,one_mul,weakWeight]
    simpa only [flatWeight,degree,one_mul] using
      div_le_self (pow_nonneg ν.coe_pos.le p.2.natAbs) (le_max_left 1 |(p.2:ℝ)|)

@[simp] theorem embedWeak_coeff (ν : PosReal) (x : FlatStage ν) (p : Fin 3×ℤ) :
    toRealSeq (embedWeak ν x) p=toRealSeq x p := by
  have h : (coeffCLM p).comp (embedWeak ν)=(coeffCLM p : FlatStage ν→L[ℂ]ℂ) := by
    apply continuousLinearMap_ext
    intro q
    rw [ContinuousLinearMap.comp_apply,embedWeak,liftCLM_single,one_smul,coeffCLM_apply,coeffCLM_apply]
    simp only [toRealSeq_single]
  exact DFunLike.congr_fun h x

private theorem euler_atom_bound (ν : PosReal) (p : Fin 3×ℤ) :
    ‖(single p (Complex.I*(p.2:ℂ)):WeakStage ν)‖ ≤
      1 * FiberTrivialization.weight (E:=WeightedScalar ℂ (flatWeight ν)) p := by
  rw [norm_single,WeightedScalar.fiberTrivialization_weight,WeightedScalar.fiberTrivialization_weight,
    one_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast,weakWeight]
  calc
    _ ≤ degree p * (flatWeight ν p / degree p) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by
        exact div_nonneg (pow_nonneg ν.coe_pos.le _) (zero_le_one.trans (le_max_left ..)))
    _ = _ := by field_simp [show degree p≠0 from (lt_of_lt_of_le zero_lt_one (le_max_left ..)).ne']

def weakEuler (ν : PosReal) : FlatStage ν→L[ℂ] WeakStage ν :=
  liftCLM (fun p => single p (Complex.I*(p.2:ℂ))) 1 (euler_atom_bound ν)

theorem weakEuler_coeff (ν : PosReal) (x : FlatStage ν) (p : Fin 3×ℤ) :
    toRealSeq (weakEuler ν x) p = Complex.I*(p.2:ℂ)*toRealSeq x p := by
  have h : (coeffCLM p).comp (weakEuler ν) = (Complex.I*(p.2:ℂ)) • (coeffCLM p) := by
    apply continuousLinearMap_ext
    intro j
    rw [ContinuousLinearMap.comp_apply,weakEuler,liftCLM_single]
    by_cases h : p=j
    · subst j
      simp only [_root_.smul_apply,coeffCLM_apply,toRealSeq_single,ite_true,smul_eq_mul,mul_one,one_smul]
    · simp only [_root_.smul_apply,coeffCLM_apply,toRealSeq_single,ite_eq_right h,smul_eq_mul,mul_zero,one_smul]
  exact DFunLike.congr_fun h x

def weakHomological (ν : PosReal) (ω ell : ℝ) (n : ℕ) (B : Stage ν→L[ℂ]Stage ν) :
    Stage ν→L[ℂ] WeakStage ν :=
  ((ω:ℂ) • weakEuler ν + ((n:ℂ)*(ell:ℂ)) • embedWeak ν).comp
      (flatEquiv ν).toContinuousLinearEquiv.toContinuousLinearMap -
    ((embedWeak ν).comp (flatEquiv ν).toContinuousLinearEquiv.toContinuousLinearMap).comp B

theorem weakHomological_coeff (ν : PosReal) (ω ell : ℝ) (n : ℕ) (B : Stage ν→L[ℂ]Stage ν)
    (x : Stage ν) (i : Fin 3) (k : ℤ) :
    toRealSeq (weakHomological ν ω ell n B x) (i,k) =
      denominator ω ell n k * coeff x i k-coeff (B x) i k := by
  simp only [weakHomological,_root_.sub_apply,_root_.add_apply,ContinuousLinearMap.comp_apply,
    _root_.smul_apply,toRealSeq_sub,toRealSeq_add,toRealSeq_smul,Pi.sub_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,weakEuler_coeff,embedWeak_coeff,denominator]
  change (ω:ℂ)*(Complex.I*(k:ℂ)*coeff x i k)+(n:ℂ)*ell*coeff x i k-coeff (B x) i k=_
  ring

def forcingWeak (ν : PosReal) : Stage ν→L[ℂ] WeakStage ν :=
  (embedWeak ν).comp (flatEquiv ν).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem forcingWeak_coeff (ν : PosReal) (y : Stage ν) (i : Fin 3) (k : ℤ) :
    toRealSeq (forcingWeak ν y) (i,k)=coeff y i k := by
  change toRealSeq (embedWeak ν (flatEquiv ν y)) (i,k)=_
  rw [embedWeak_coeff,flatEquiv_apply_coeff]

theorem weakHomological_eq_iff (ν : PosReal) (ω ell : ℝ) (n : ℕ) (B : Stage ν→L[ℂ]Stage ν)
    (x y : Stage ν) :
    HomologicalEq ω ell n B x y ↔ weakHomological ν ω ell n B x=forcingWeak ν y := by
  constructor
  · intro h
    apply ext_toRealSeq
    funext p
    rcases p with ⟨i,k⟩
    simpa only [weakHomological_coeff,forcingWeak_coeff] using h i k
  · intro h i k
    rw [←weakHomological_coeff,h,forcingWeak_coeff]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
