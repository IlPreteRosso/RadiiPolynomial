import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.UniversalProperty
import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.SymbolAction

/-!
# The weighted ℓ¹ algebra action on weighted ℓᵖ

With a positive submultiplicative symbol weight and a moderate state weight,
`symbolAction` lifts the unital multiplicative family of shifts as a continuous
algebra homomorphism into state endomorphisms. `symbolAction₀_eq` identifies its
underlying continuous linear map with the bounded symbol action.
-/

open scoped ENNReal NNReal

noncomputable section

namespace RadiiPolynomial
namespace WeightedLp

section Lift

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {M : Type*} [AddCommGroup M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {v : M → ℝ} {C : ℝ}

variable [CompleteSpace 𝕜] [DecidableEq M] [SubMulWeightBase v]

variable (hC : Moderate (FiberTrivialization.weight (E := E)) v C)

/-- **The symbol action through the universal property of `ℓ¹_v`**: the library's
`lpOneAlg.liftAlgHom` applied to the shift family (`S_0 = 1`, `S_{j+l} = S_j S_l`,
`‖S_l‖ ≤ C v_l`; the target `WeightedLp M E p →L[𝕜] WeightedLp M E p` is a complete normed
algebra). -/
def symbolAction :
    lpOneAlg M (WeightedScalar 𝕜 v) →A[𝕜] (WeightedLp M E p →L[𝕜] WeightedLp M E p) :=
  haveI := completeSpace_carrier (𝕜 := 𝕜) (E := E) (p := p)
  lpOneAlg.liftAlgHom (shift (p := p) hC) C (norm_shift_le_weight hC) (shift_zero hC)
    (shift_add hC)

/-- The algebra lift sends the unit atom at `l` to the shift `S_l`. -/
@[simp] theorem symbolAction_single (l : M) :
    symbolAction (p := p) hC (lpOneAlg.single l 1) = shift hC l :=
  haveI := completeSpace_carrier (𝕜 := 𝕜) (E := E) (p := p)
  lpOneAlg.liftAlgHom_single _ _ _ _ _ l

/-- **The operator series is the algebra lift**: `symbolAction₀ = symbolAction` as continuous
linear maps (valid for every carrier exponent, `∞` included). Both are the lift of the shifts,
so they agree by definition. -/
theorem symbolAction₀_eq :
    symbolAction₀ (p := p) hC = (symbolAction hC).toContinuousLinearMap :=
  rfl

theorem symbolAction₀_apply_eq (a : lpOneAlg M (WeightedScalar 𝕜 v)) :
    symbolAction₀ (p := p) hC a = symbolAction hC a :=
  rfl

/-- Multiplicativity of the operator series, inherited from the lift:
`M_{a * b} = M_a ∘ M_b`. -/
theorem symbolAction₀_mul (a b : lpOneAlg M (WeightedScalar 𝕜 v)) :
    symbolAction₀ (p := p) hC (a * b) = (symbolAction₀ hC a).comp (symbolAction₀ hC b) :=
  map_mul (symbolAction hC) a b

/-- Unitality of the operator series, inherited from the lift: `M_1 = 1`. -/
theorem symbolAction₀_one : symbolAction₀ (p := p) hC 1 = 1 :=
  map_one (symbolAction hC)

/-- `‖symbolAction‖ ≤ C` (as a continuous linear map). -/
theorem norm_symbolAction_le : ‖(symbolAction (p := p) hC).toContinuousLinearMap‖ ≤ C :=
  norm_symbolAction₀_le hC


end Lift

end WeightedLp
end RadiiPolynomial
