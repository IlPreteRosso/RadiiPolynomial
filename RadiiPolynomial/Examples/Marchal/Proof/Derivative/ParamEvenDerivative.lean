import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ColumnNumerator

/-! Parameter reflection is preserved by the round-phase derivative.
The parameter-independent time operators give the negative parameter
modes from the positive ones. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩
private theorem frequency_parameter :
    reflectParameter RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega=RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega := by
  unfold RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega
  simp only [map_smul,map_sub,map_add,map_one,reflectParameter,autMap_single]
  change (1/2:ℂ) • (1:Family) - (1/4:ℂ) • (single (0,-1) 1+single (0,1) 1) =
    (1/2:ℂ) • (1:Family) - (1/4:ℂ) • (single (0,1) 1+single (0,-1) 1)
  rw [add_comm (single (0,-1) (1:ℂ) : Family)]

private theorem factor_parameter (v : Ambient) (hv : ∀ i, reflectParameter (v i)=v i) (f : Factor) :
    reflectParameter (factorLinear roundedDelta f v)=factorLinear roundedDelta f v := by
  cases f with
  | frequency => simp [factorLinear]
  | state j => exact hv j
  | reflected j =>
    change reflectParameter (timeReflect (v j))=timeReflect (v j)
    rw [reflectParameter_timeReflect,hv]
  | delay s j =>
    change reflectParameter (roundedDelta s (v j))=roundedDelta s (v j)
    have h := reflectParameter_diag (fun p => roundedSymbol s p.1) 2
      (fun p => roundedSymbol_le s p.1) (by intros; rfl) (v j)
    change reflectParameter (roundedDelta s (v j))=roundedDelta s (reflectParameter (v j)) at h
    rwa [hv j] at h

private theorem value_parameter (x : Ambient) (hx : ∀ i, reflectParameter (x i)=x i) (f : Factor) :
    reflectParameter (factorValue roundedDelta f x)=factorValue roundedDelta f x := by
  rw [factorValue,map_add,factor_parameter _ hx]
  cases f <;> simp [factorConstant,frequency_parameter]

private theorem factors_parameter (x : Ambient) (hx : ∀ i, reflectParameter (x i)=x i)
    (l : List Factor) : reflectParameter (factorsValue roundedDelta x l)=factorsValue roundedDelta x l := by
  induction l with
  | nil => simp [factorsValue]
  | cons f l ih => rw [factorsValue,map_mul,value_parameter _ hx,ih]

private theorem observe_parameter (o : Observation) (f : Family) :
    reflectParameter (observationLinear o f)=observationLinear o (reflectParameter f) := by
  cases o with
  | identity => rfl
  | atZero => exact reflectParameter_atTimeZero f
  | average =>
    change reflectParameter (timeMean f)=timeMean (reflectParameter f)
    unfold timeMean
    exact reflectParameter_diag (fun p : ℤ×ℤ => if p.1=0 then (1:ℂ) else 0) 1
      (fun p => by split_ifs <;> simp) (by intros; rfl) f

private theorem term_parameter (v : Ambient) (hv : ∀ i, reflectParameter (v i)=v i) (t : SignedTerm) :
    reflectParameter (termAction roundedDelta regeneratedAmbient v t)=
      termAction roundedDelta regeneratedAmbient v t := by
  have hc (i : Fin 10) : reflectParameter (regeneratedAmbient i)=regeneratedAmbient i :=
    (reflectParameter_fix _).mpr (((mem_iff_marks _).mp regeneratedCenter.property).1 i)
  unfold termAction
  rw [map_smul,observe_parameter,map_mul,factor_parameter _ hv,factors_parameter _ hc]

private theorem low_parameter (v : Ambient) (hv : ∀ i, reflectParameter (v i)=v i) (i : Fin 10) :
    reflectParameter (lowerWordsDerivative roundedDelta regeneratedAmbient i v)=
      lowerWordsDerivative roundedDelta regeneratedAmbient i v := by
  rw [lowerWordsDerivative_expanded,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  exact term_parameter v hv t

theorem roundedRaw_parameter (v : Ambient) (hv : ∀ i, reflectParameter (v i)=v i) (i : Fin 10) :
    reflectParameter (roundedRawDerivative v i)=roundedRawDerivative v i := by
  rw [roundedRawDerivative,gatherRows_apply,add_apply,map_add,low_parameter v hv,truncation_by_source]
  split_ifs
  · change reflectParameter (finiteDeriv (v _)) + _ = _
    have h (f : Family) : reflectParameter (finiteDeriv f)=finiteDeriv (reflectParameter f) :=
      reflectParameter_diag _ _ _ (by intros; rfl) f
    rw [h,hv]
    rfl
  · rw [map_zero]

private theorem reflectParameter_atom0 (k : ℤ) (c : ℂ) :
    reflectParameter (single (k,0) c)=single (k,0) c := by
  rw [single_smul,map_smul,reflectParameter,autMap_single]
  rfl

theorem roundedDirection_parameterEven (j : Fin 10) (k : ℤ) (i : Fin 10) :
    familyParamEven (roundedRawDerivative (columnDirection j k 0) i) := by
  apply (reflectParameter_fix _).mp
  apply roundedRaw_parameter
  intro r
  have hFixed : reflectParameter (timeDirection j k 0)=timeDirection j k 0 := by
    unfold timeDirection
    rw [map_list_sum,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    exact reflectParameter_atom0 p.1 (gaussianValue p.2)
  change reflectParameter (rowProject r (injectL j (timeDirection j k 0)))=
    rowProject r (injectL j (timeDirection j k 0))
  rw [project_inject]
  split_ifs
  · exact hFixed
  · exact map_zero _

theorem integerDecode_injective : Function.Injective integerDecode := by
  intro a b h
  unfold integerDecode at h
  have hD : (derivativeDenom:ℂ)⁻¹≠0 := by
    apply inv_ne_zero
    norm_num [derivativeDenom,RadiiPolynomial.Examples.Marchal.Internal.Residual.scaleNat]
  have h' := mul_left_cancel₀ hD h
  have hr := congrArg Complex.re h'
  have hi := congrArg Complex.im h'
  simp [gaussianValue,gauss] at hr hi
  exact Prod.ext (by exact_mod_cast hr) (by exact_mod_cast hi)

theorem numerator_even_parameter (j i : Fin 10) (k l n : ℤ) (hl : l.natAbs ≤ 70) :
    derivativeNumerator (bucketGroups groupCatalogue.toList) (j,k) (i,l) (-n) =
      derivativeNumerator (bucketGroups groupCatalogue.toList) (j,k) (i,l) n := by
  apply integerDecode_injective
  rw [←numericalColumn_agrees j i k l (-n) hl,←numericalColumn_agrees j i k l n hl]
  rw [roundedDirection_parameterEven j k i l n]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
