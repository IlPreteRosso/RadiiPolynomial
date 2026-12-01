import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CenterProfile
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ProductVariation
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ResidualWords

/-! Per-coordinate product variation for the literal Marchal derivative. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.ResidualPerturbation
open RadiiPolynomial
open Complex
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

local instance : NormalizedWeight (prodWeight timeWeight parameterWeight) where
  weight_zero := by simp [prodWeight,timeWeight,parameterWeight,unitWeight]

structure VariationBudget where
  height : ℚ
  slope : ℚ
  variation : ℚ

def primitiveBudget : Factor → VariationBudget
  | .state j => ⟨coordinateCeiling j,1,0⟩
  | .reflected j => ⟨coordinateCeiling j,1,0⟩
  | .delay _ j => ⟨2*coordinateCeiling j,2,0⟩
  | .frequency => ⟨1,0,0⟩

theorem primitive_variation_zero (f : Factor) : (primitiveBudget f).variation = 0 := by
  cases f <;> rfl

def VariationBudget.mul (u v : VariationBudget) : VariationBudget :=
  ⟨u.height*v.height,u.slope*v.height+u.height*v.slope,
    2*u.slope*v.slope+u.height*v.variation+v.height*u.variation⟩

def productBudget : List Factor → VariationBudget
  | [] => ⟨1,0,0⟩
  | f::rest => (primitiveBudget f).mul (productBudget rest)

theorem norm_rowProject_le (j : Fin 10) : ‖rowProject j‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact coordinate_le_sum x j

theorem factorSlope_norm (f : Factor) :
    ‖factorLinear exactDelta f‖ ≤ ((primitiveBudget f).slope:ℝ) := by
  cases f with
  | state j => simpa only [factorLinear,primitiveBudget,Rat.cast_one] using norm_rowProject_le j
  | reflected j =>
    have ht : ‖timeReflect.toContinuousLinearMap‖≤1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      rw [one_mul]
      exact norm_reflect_le x
    have h := (ContinuousLinearMap.opNorm_comp_le timeReflect.toContinuousLinearMap (rowProject j)).trans
      (mul_le_mul ht (norm_rowProject_le j) (norm_nonneg _) zero_le_one)
    simpa only [factorLinear,primitiveBudget,Rat.cast_one,one_mul] using h
  | delay s j =>
    have h := (ContinuousLinearMap.opNorm_comp_le (exactDelta s) (rowProject j)).trans
      (mul_le_mul (norm_exactDelta_le s) (norm_rowProject_le j) (norm_nonneg _) (by norm_num))
    simpa only [factorLinear,primitiveBudget,Rat.cast_ofNat,mul_one] using h
  | frequency => simp [factorLinear,primitiveBudget]

theorem factorValue_norm (x : Ambient) (hx : ‖x-regeneratedAmbient‖≤1/10^6) (f : Factor) :
    ‖factorValue exactDelta f x‖≤((primitiveBudget f).height:ℝ) := by
  cases f with
  | state j =>
    change ‖x j+0‖ ≤ (coordinateCeiling j:ℝ)
    rw [add_zero]
    exact ceiling_apply x hx j
  | reflected j =>
    change ‖timeReflect (x j)+0‖≤_
    rw [add_zero]
    exact (norm_reflect_le _).trans (ceiling_apply x hx j)
  | delay s j =>
    change ‖exactDelta s (x j)+0‖≤_
    rw [add_zero]
    have hf := ((exactDelta s).le_of_opNorm_le (norm_exactDelta_le s) (x j)).trans
      (mul_le_mul_of_nonneg_left (ceiling_apply x hx j) (by norm_num:(0:ℝ)≤2))
    simpa only [primitiveBudget,Rat.cast_mul,Rat.cast_ofNat] using hf
  | frequency => simpa only [primitiveBudget,Rat.cast_one,factorValue,factorLinear,
      factorConstant,zero_apply,zero_add] using norm_omega_le

theorem factorPair (x y h : Ambient)
    (hx : ‖x-regeneratedAmbient‖≤1/10^6) (hy : ‖y-regeneratedAmbient‖≤1/10^6) (f : Factor) :
    LinearizedPair (factorValue exactDelta f x) (factorValue exactDelta f y)
      (factorLinear exactDelta f h) (factorLinear exactDelta f h)
      ‖x-y‖ ‖h‖ ((primitiveBudget f).height:ℝ) ((primitiveBudget f).slope:ℝ) 0 := by
  have he : factorValue exactDelta f x - factorValue exactDelta f y =
    factorLinear exactDelta f (x-y) := by simp [factorValue,map_sub]
  have hn := (factorLinear exactDelta f).le_of_opNorm_le (factorSlope_norm f) h
  refine ⟨⟨factorValue_norm x hx f,factorValue_norm y hy f,?_⟩,⟨hn,hn,by simp⟩⟩
  rw [he]
  exact (factorLinear exactDelta f).le_of_opNorm_le (factorSlope_norm f) (x-y)

theorem productPair (x y h : Ambient)
    (hx : ‖x-regeneratedAmbient‖≤1/10^6) (hy : ‖y-regeneratedAmbient‖≤1/10^6) (l : List Factor) :
    LinearizedPair (factorsValue exactDelta x l) (factorsValue exactDelta y l)
      (factorsDerivative exactDelta x l h) (factorsDerivative exactDelta y l h)
      ‖x-y‖ ‖h‖ ((productBudget l).height:ℝ) ((productBudget l).slope:ℝ)
      ((productBudget l).variation:ℝ) := by
  induction l with
  | nil =>
    simp only [factorsValue,factorsDerivative,productBudget,Rat.cast_one,Rat.cast_zero,zero_apply]
    exact ⟨⟨by simp,by simp,by simp⟩,⟨by simp,by simp,by simp⟩⟩
  | cons f tail ih =>
    have h := (factorPair x y h hx hy f).mul ih
    simpa only [productBudget,VariationBudget.mul,Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat,
      primitive_variation_zero,Rat.cast_zero,factorsValue,factorsDerivative,add_apply,
      smul_apply,smul_eq_mul] using h

theorem norm_observationLinear_le (s : Observation) : ‖observationLinear s‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  cases s
  · exact le_rfl
  · exact norm_atTimeZero_le f
  · exact norm_mean_le f

def wordVariation (w : Word) : ℚ :=
  (w.sign.natAbs:ℚ)*(productBudget w.factors).variation

theorem wordVariation_apply (x y h : Ambient)
    (hx : ‖x-regeneratedAmbient‖≤1/10^6) (hy : ‖y-regeneratedAmbient‖≤1/10^6) (w : Word) :
    ‖wordDerivative exactDelta x w h-wordDerivative exactDelta y w h‖ ≤
      (wordVariation w:ℝ)*‖x-y‖*‖h‖ := by
  let O := observationLinear w.observation
  let a := factorsDerivative exactDelta x w.factors h
  let b := factorsDerivative exactDelta y w.factors h
  change ‖(w.sign:ℂ) • O a-(w.sign:ℂ) • O b‖ ≤ _
  rw [← smul_sub,←map_sub,norm_smul,Complex.norm_intCast,← Int.cast_abs,← Nat.cast_natAbs]
  have ho : ‖O (a-b)‖≤‖a-b‖ := by
    simpa only [one_mul] using O.le_of_opNorm_le (norm_observationLinear_le w.observation) (a-b)
  have hv := (productPair x y h hx hy w.factors).derivatives.diff
  change ‖a-b‖ ≤ ((productBudget w.factors).variation:ℝ)*‖h‖*‖x-y‖ at hv
  refine (mul_le_mul_of_nonneg_left (ho.trans hv) (by positivity)).trans ?_
  unfold wordVariation
  push_cast
  exact le_of_eq (by ring)

def rowVariation (j : Fin 10) : ℚ :=
  ((residualWords j).map wordVariation).sum

def totalVariation : ℚ := ∑ j : Fin 10, rowVariation j

theorem totalVariation_check : 30*totalVariation ≤ 105000 := by native_decide

private theorem variation_list (x y h : Ambient)
    (hx : ‖x-regeneratedAmbient‖≤1/10^6) (hy : ‖y-regeneratedAmbient‖≤1/10^6)
    (l : List Word) :
    ‖((l.map (wordDerivative exactDelta x)).sum) h -
      ((l.map (wordDerivative exactDelta y)).sum) h‖ ≤
        ((l.map wordVariation).sum:ℝ)*‖x-y‖*‖h‖ := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons,List.sum_cons,add_apply,Rat.cast_add]
    have hdiff : ∀ a b c d : Family, (a+b)-(c+d)=(a-c)+(b-d) := by intros; abel
    rw [hdiff]
    exact ((norm_add_le _ _).trans (add_le_add (wordVariation_apply x y h hx hy w) ih)).trans_eq
      (by ring)

theorem lowerVariation_apply (x y h : Ambient)
    (hx : ‖x-regeneratedAmbient‖≤1/10^6) (hy : ‖y-regeneratedAmbient‖≤1/10^6) (j : Fin 10) :
    ‖lowerWordsDerivative exactDelta x j h-lowerWordsDerivative exactDelta y j h‖ ≤
      (rowVariation j:ℝ)*‖x-y‖*‖h‖ :=
  variation_list x y h hx hy (residualWords j)

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
