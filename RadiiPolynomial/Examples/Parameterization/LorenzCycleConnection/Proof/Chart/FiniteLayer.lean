import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.FlatStage

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadNumeric

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Exact finite Fourier matrices and the weighted column criterion. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Matrix Finset

def headWeight (ν : PosReal) (j : Key) : ℝ := (ν:ℝ)^(mode j.val).natAbs

instance (ν : PosReal) : PosWeight (headWeight ν) := ⟨fun _=>pow_pos ν.coe_pos _⟩

abbrev FiniteLayer (ν : PosReal) :=
  lpOneAlg Key (WeightedScalar ℂ (headWeight ν))

def matColumn (ν : PosReal) (A : Matrix Key Key ℂ) (j : Key) : FiniteLayer ν :=
  ∑ i : Key, single i (A i j)

theorem matColumn_coeff (ν : PosReal) (A : Matrix Key Key ℂ) (i j : Key) :
    toRealSeq (matColumn ν A j) i=A i j := by
  rw [matColumn,toRealSeq_finset_sum]
  simp [toRealSeq_single]

def matCLM (ν : PosReal) (A : Matrix Key Key ℂ) : FiniteLayer ν→L[ℂ] FiniteLayer ν :=
  ∑ j : Key, (coeffCLM j).smulRight (matColumn ν A j)

theorem matCLM_rows (ν : PosReal) (A : Matrix Key Key ℂ) (x : FiniteLayer ν) :
    toRealSeq (matCLM ν A x)=A.mulVec (toRealSeq x) := by
  funext i
  simp only [matCLM,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,coeffCLM_apply,
    toRealSeq_finset_sum,toRealSeq_smul,Pi.smul_apply,smul_eq_mul,matColumn_coeff,
    Matrix.mulVec,dotProduct,mul_comm]

theorem matCLM_norm_le (ν : PosReal) (A : Matrix Key Key ℂ) (Q : ℝ)
    (hQ : 0≤Q)
    (h : ∀ j : Key, ∑ i : Key, headWeight ν i*‖A i j‖ ≤ Q*headWeight ν j) :
    ‖matCLM ν A‖≤Q := by
  have hcol (j : Key) : ‖matColumn ν A j‖ ≤ Q *
      FiberTrivialization.weight (E := WeightedScalar ℂ (headWeight ν)) j := by
    rw [WeightedScalar.fiberTrivialization_weight]
    apply (norm_sum_le _ _).trans
    simpa only [norm_single,WeightedScalar.fiberTrivialization_weight,mul_comm] using h j
  let T := liftCLM (matColumn ν A) Q hcol
  have he : matCLM ν A=T := by
    apply continuousLinearMap_ext
    intro j
    apply ext_toRealSeq
    funext i
    rw [matCLM_rows,show T (single j 1)=matColumn ν A j from by
        dsimp [T]; rw [liftCLM_single,one_smul],
      matColumn_coeff]
    simp [Matrix.mulVec,dotProduct,toRealSeq_single]
  rw [he]
  exact norm_liftCLM_le _ _ hQ

theorem matCLM_mul (ν : PosReal) (A B : Matrix Key Key ℂ) :
    matCLM ν (A*B)=(matCLM ν A).comp (matCLM ν B) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.comp_apply]
  apply ext_toRealSeq
  rw [matCLM_rows,matCLM_rows,matCLM_rows,Matrix.mulVec_mulVec]

theorem matCLM_sub (ν : PosReal) (A B : Matrix Key Key ℂ) :
    matCLM ν (A-B)=matCLM ν A-matCLM ν B := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_toRealSeq
  rw [matCLM_rows,_root_.sub_apply,toRealSeq_sub,matCLM_rows,matCLM_rows,Matrix.sub_mulVec]

theorem matCLM_id (ν : PosReal) :
    matCLM ν (1:Matrix Key Key ℂ)=1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_toRealSeq
  rw [matCLM_rows,Matrix.one_mulVec]
  rfl

instance (ν : PosReal) : FiniteDimensional ℂ (FiniteLayer ν) :=
  FiniteDimensional.of_injective (toRealSeqₗ (𝕜:=ℂ)) fun _ _ h => ext_toRealSeq h

theorem matCLM_injective_of_defect (ν : PosReal) (A B : Matrix Key Key ℂ)
    (q : ℝ) (hq : 0≤q) (hq₁ : q<1)
    (h : ∀ j, ∑ i, headWeight ν i*‖(1-A*B) i j‖≤q*headWeight ν j) :
    Function.Injective (matCLM ν A) := by
  have ht := matCLM_norm_le ν (1-A*B) q hq h
  rw [matCLM_sub,matCLM_id,matCLM_mul] at ht
  have hU : IsUnit ((matCLM ν A)*(matCLM ν B)) := by
    rw [←ContinuousLinearMap.mul_def] at ht
    have H := isUnit_one_sub_of_norm_lt_one (ht.trans_lt hq₁)
    simpa only [sub_sub_cancel] using H
  let : IsDedekindFiniteMonoid (FiniteLayer ν→L[ℂ] FiniteLayer ν) :=
    (MulEquivClass.isDedekindFiniteMonoid_iff (Module.End.toContinuousLinearMap (FiniteLayer ν))).mp inferInstance
  obtain ⟨u,hu⟩ := isUnit_of_mul_isUnit_left hU
  rw [←hu]
  exact (ContinuousLinearEquiv.unitsEquiv ℂ (FiniteLayer ν) u).injective

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
