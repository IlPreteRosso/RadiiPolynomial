import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PairedEntries
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.HeadHilbert

noncomputable section
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell Complex ContinuousLinearMap
open scoped BigOperators ComplexConjugate
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

def cosineHeadVec (N : ℕ) (x : SeriesL2) : EuclideanSpace ℝ (Fin (N+1)) :=
  WithLp.toLp 2 (fun j => modeMass j.val*(x (j.val:ℤ)).re)

theorem cosineHeadVec_apply (N : ℕ) (x : SeriesL2) (j : Fin (N+1)) :
    cosineHeadVec N x j=modeMass j.val*(x (j.val:ℤ)).re := rfl

theorem cosineHeadVec_sub (N : ℕ) (x z : SeriesL2) :
    cosineHeadVec N (x-z)=cosineHeadVec N x-cosineHeadVec N z := by
  ext j
  change cosineHeadVec N (x-z) j=cosineHeadVec N x j-cosineHeadVec N z j
  simp only [cosineHeadVec_apply,FunLike.coe_sub,Pi.sub_apply,Complex.sub_re,mul_sub]

theorem cosineHeadVec_low (N : ℕ) (x : SeriesL2) :
    cosineHeadVec N (lowCut N x)=cosineHeadVec N x := by
  ext j
  simp only [cosineHeadVec_apply,lowCut_coeff,Int.natAbs_natCast,ite_eq_left (Nat.le_of_lt_succ j.isLt)]

theorem cosineHeadVec_norm (N : ℕ) (x : SeriesL2) (he : SeriesEven x) (hr : SeriesReal x) :
    ‖cosineHeadVec N x‖=‖lowCut N x‖ := by
  apply le_antisymm <;> apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  all_goals
    rw [EuclideanSpace.real_norm_sq_eq,head_sq he N]
    simp only [cosineHeadVec_apply,mul_pow,modeMass_sq]
    have hReal (j : Fin (N+1)) : ((x (j.val:ℤ)).re:ℂ)=x (j.val:ℤ) := by
      apply Complex.ext <;> simp [hr _]
    have hNorm (j : Fin (N+1)) : ‖x (j.val:ℤ)‖^2 = ((x (j.val:ℤ)).re)^2 := by
      calc
        _ = ‖((x (j.val:ℤ)).re:ℂ)‖^2 := congrArg (fun z : ℂ => ‖z‖^2) (hReal j).symm
        _ = _ := by rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    simp_rw [hNorm]; exact le_rfl

private theorem D_paired_head_coeff (w : WaveCase) (i j : Fin (w.data.order+1)) :
    D w (pairedMode j.val) (i.val:ℤ) =
      (((if i=j then 1 else 0)+
        cellLiftSymbol (caseModel w) w.data.halfWidth i.val *
        centerMulRow w.data i.val j.val /
        cellLinearSymbol (caseModel w) w.data.halfWidth j.val : ℝ):ℂ) := by
  rw [D_paired_coeff,lambdaAt_cellLift]
  have h₀ : ((i.val:ℤ).natAbs=j.val) ↔ i=j := by
    rw [Int.natAbs_natCast,Fin.val_inj]
  simp only [h₀]
  unfold centerMulRow centerCoeff
  have h : ((i.val:ℤ)+(j.val:ℤ)).natAbs=i.val+j.val := by
    rw [← Int.natCast_add,Int.natAbs_natCast]
  rw [h]
  by_cases hij : i=j <;> by_cases hj : j.val=0 <;>
    simp only [hij,hj,ite_true,ite_false] <;> push_cast <;> ring

private theorem D_headVec (w : WaveCase) (x : SeriesL2) (he : SeriesEven x) :
    cosineHeadVec w.data.order (D w (lowCut w.data.order x)) =
      matrixCLM (finiteReference (caseModel w) w.data) (cosineHeadVec w.data.order x) := by
  ext i
  rw [cosineHeadVec_apply,matrixCLM_apply,head_paired _ _ he,map_sum,sum_read,Complex.re_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  change modeMass i.val*((x (j.val:ℤ)) * D w (pairedMode j.val) (i.val:ℤ)).re = _
  rw [D_paired_head_coeff,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    cosineHeadVec_apply]
  unfold finiteReference
  by_cases h : i=j
  · subst j
    simp only [ite_true]
    field_simp [(RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell.modeMass_pos i.val).ne']
  · simp only [h,ite_false,zero_add]
    field_simp [(RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell.modeMass_pos j.val).ne']

private theorem B_headVec (w : WaveCase) (x : SeriesL2) :
    cosineHeadVec w.data.order (B w x) =
      matrixCLM (normalizedMatrix (caseMatrix w)) (cosineHeadVec w.data.order x) := by
  ext i
  rw [cosineHeadVec_apply,matrixCLM_apply]
  unfold B
  rw [seriesB_coeff,dite_eq_left (by simpa only [Int.natAbs_natCast] using Nat.le_of_lt_succ i.isLt),
    Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hi : (⟨(i.val:ℤ).natAbs,by simpa only [Int.natAbs_natCast] using i.isLt⟩ :
      Fin (w.data.order+1))=i := by ext; simp
  rw [hi,cosineHeadVec_apply,Complex.mul_re]
  simp only [Complex.ratCast_re,Complex.ratCast_im,zero_mul,sub_zero,normalizedMatrix]
  field_simp [(RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell.modeMass_pos j.val).ne']

theorem cosineHeadVec_defect (w : WaveCase) (x : SeriesL2) (he : SeriesEven x) :
    cosineHeadVec w.data.order (waveDefect w (lowCut w.data.order x)) =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (w.data.order+1))) -
        (matrixCLM (normalizedMatrix (caseMatrix w))).comp
          (matrixCLM (finiteReference (caseModel w) w.data))) (cosineHeadVec w.data.order x) := by
  change cosineHeadVec w.data.order (lowCut w.data.order x-B w (D w (lowCut w.data.order x))) = _
  rw [cosineHeadVec_sub,cosineHeadVec_low,B_headVec,D_headVec w x he]
  rfl

theorem pp_bound_of_finite (w : WaveCase) (x : SeriesL2) (he : SeriesEven x) (hr : SeriesReal x)
    {Z : ℝ} (hZ : finiteDefect (caseModel w) w.data (caseMatrix w) ≤ Z) :
    ‖lowCut w.data.order (waveDefect w (lowCut w.data.order x))‖ ≤ Z*‖lowCut w.data.order x‖ := by
  let y := lowCut w.data.order x
  have hy := realEven_bridge (low_even he : SeriesEven y) (low_real hr : SeriesReal y)
  have hD : IsRealEvenSeries (D w y) := cellDerivative_realEven _ _ _ _ _ hy
  have hBD : IsRealEvenSeries (B w (D w y)) := seriesB_realEven _ _ _ hD
  have hz : IsRealEvenSeries (waveDefect w y) := hy.sub hBD
  rw [← cosineHeadVec_norm _ _ hz.1 (real_bridge hz),cosineHeadVec_defect w x he,
    ← cosineHeadVec_norm _ _ he hr]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hZ (norm_nonneg _))

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
