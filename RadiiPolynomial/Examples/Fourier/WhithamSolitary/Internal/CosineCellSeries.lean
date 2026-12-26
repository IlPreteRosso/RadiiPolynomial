import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CellParity
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PeriodicProfiles
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SignedSum
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CoarseVariation

noncomputable section
open MeasureTheory Set Complex ContinuousLinearMap
open scoped ENNReal ComplexConjugate

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

variable (d : ℝ) [hd : Fact (0 < d)]
local instance : Fact (0 < 2*d) := ⟨by linarith [hd.out]⟩

def graphCellSeries : GraphState →L[ℝ] SeriesL2 :=
  ((@AddCircle.fourierBasis (2*d) _).repr.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
    (((restrictCellCLM d).restrictScalars ℝ).comp
      (embedL2.comp evenSpectralSubmodule.subtypeL))

theorem graphCellSeries_coeff (u : GraphState) (i : ℤ) :
    graphCellSeries d u i = AddCircle.fourierCoeff (restrictToCell d (embedL2 u.1)) i :=
  AddCircle.fourierBasis_repr _ _

theorem graphCellSeries_even (u : GraphState) (i : ℤ) : graphCellSeries d u (-i)=graphCellSeries d u i := by
  simp only [graphCellSeries_coeff]
  exact (restrictToCell_even_real d u).1 i

theorem graphCellSeries_real (u : GraphState) (i : ℤ) :
    conj (graphCellSeries d u i) = graphCellSeries d u i := by
  simp only [graphCellSeries_coeff]
  exact (restrictToCell_even_real d u).2 i

theorem ofReal_re_eq_of_conj (z : ℂ) (h : conj z=z) : (z.re:ℂ)=z := by
  exact Complex.conj_eq_iff_re.mp h

theorem periodCoeff_congr_cell (f g : ℝ→ℂ)
    (h : f =ᵐ[volume.restrict (Ioo (-d) d)] g) (i : ℤ) :
    periodCoeff hd.out f i = periodCoeff hd.out g i := by
  rw [periodCoeff_eq_integral,periodCoeff_eq_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

theorem restrictToCell_periodCoeff (f : ComplexL2) (i : ℤ) :
    AddCircle.fourierCoeff (restrictToCell d f) i = periodCoeff hd.out f i := by
  rw [congrFun (AddCircle.fourierCoeff_congr_ae (restrictToCell_ae d f)) i, AddCircle.fourierCoeff_liftIoc_eq]
  have hper {r : ℝ} (hr : -d<r) (he : r=d) :
      AddCircle.fourierCoeffOn hr (f:ℝ→ℂ) i = periodCoeff hd.out f i := by subst r; rfl
  exact hper _ (by ring)

theorem graphCellSeries_periodCoeff (u : GraphState) (i : ℤ) :
    graphCellSeries d u i = periodCoeff hd.out (fun x => (u.1 x:ℂ)) i := by
  rw [graphCellSeries_coeff,restrictToCell_periodCoeff]
  apply periodCoeff_congr_cell
  exact (embedL2_ae u.1).filter_mono (ae_mono Measure.restrict_le_self)

theorem analyse_graphCellSeries {n : ℕ} (u : GraphState) (i : Fin n) :
    analyse hd.out n u i =
      Real.sqrt (2*d)*modeMass i.val*(graphCellSeries d u i.val).re := by
  rw [graphCellSeries_periodCoeff]
  exact analyse_periodCoeff hd.out u i

theorem modeMass_pos (n : ℕ) : 0 < modeMass n := by
  unfold modeMass
  split_ifs <;> positivity

theorem cellOperator_series_head {N : ℕ}
    (U : Matrix (Fin (N+1)) (Fin (N+1)) ℚ) (W : Fin (N+1)→ℝ)
    (u : GraphState) (i : Fin (N+1)) :
    graphCellSeries d (cellOperator hd.out U W u) (i.val:ℤ) =
      ∑ j : Fin (N+1), (U i j:ℂ)*graphCellSeries d u (j.val:ℤ) := by
  let x := graphCellSeries d u
  let y := graphCellSeries d (cellOperator hd.out U W u)
  have hA := congrArg (fun x : EuclideanSpace ℝ (Fin (N+1)) => x i)
    (analyse_cellOperator hd.out U W u)
  change analyse hd.out (N+1) (cellOperator hd.out U W u) i =
    matrixCLM (normalizedMatrix U) (analyse hd.out (N+1) u) i at hA
  rw [matrixCLM_apply,analyse_graphCellSeries] at hA
  simp_rw [analyse_graphCellSeries] at hA
  let w := Real.sqrt (2*d)*modeMass i.val
  have hw : w ≠ 0 := mul_ne_zero (Real.sqrt_pos.2 (by linarith [hd.out])).ne' (modeMass_pos _).ne'
  have hS : w * (y i.val).re = w*(∑ j : Fin (N+1), (U i j:ℝ)*(x j.val).re) := by
    refine hA.trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold normalizedMatrix w x
    field_simp [(modeMass_pos j.val).ne']
  have hre := mul_left_cancel₀ hw hS
  have hcomplex := congrArg (fun z : ℝ => (z:ℂ)) hre
  push_cast at hcomplex
  rw [ofReal_re_eq_of_conj _ (graphCellSeries_real d _ _)] at hcomplex
  simpa only [x,y,ofReal_re_eq_of_conj _ (graphCellSeries_real d _ _)] using hcomplex

theorem circle_character_cosine (i : ℤ) (x : ℝ) :
    AddCircle.fourier i (x : AddCircle (2*d)) + AddCircle.fourier (-i) (x : AddCircle (2*d)) =
      2*(cellCos d i x : ℂ) := by
  rw [cellFourierCharacter d hd.out,cellFourierCharacter d hd.out,cellCos,
    show cellFrequency d (-i)*x = -(cellFrequency d i*x) by unfold cellFrequency; push_cast; ring]
  rw [Complex.ofReal_neg,Complex.ofReal_cos,Complex.two_cos]

private theorem mode_series_high (n : ℕ) (k : ℤ) (hk : n<k.natAbs) :
    graphCellSeries d (modeL2 d n) k=0 := by
  let U := restrictToCell d (embedL2 (modeL2 d n).1)
  let F := fun t : AddCircle (2*d) =>
    (cellScale d n:ℂ)/2 * (AddCircle.fourier n t+AddCircle.fourier (-(n:ℤ)) t)
  have hF : Continuous F := by unfold F; fun_prop
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hP : MemLp F 2 AddCircle.haarAddCircle :=
    MemLp.of_bound hF.aestronglyMeasurable B (Filter.Eventually.of_forall fun t => hB t (mem_univ _))
  let V := hP.toLp F
  have h : U=V := by
    apply restrictToCell_pullback_faithful d
    have hAc : volume.restrict (Ioo (-d) d) ≪ (volume : Measure ℝ) :=
      Measure.absolutelyContinuous_of_le Measure.restrict_le_self
    filter_upwards [restrictToCell_pullback d _,hAc.ae_eq (embedL2_ae (modeL2 d n).1),
      hAc.ae_eq (modeL2_ae d n),cellPullback_ae d hP.coeFn_toLp,
      ae_restrict_mem (μ:=volume) (s:=Ioo (-d) d) measurableSet_Ioo]
      with x h₁ h₂ h₃ h₄ hx
    change U (x:AddCircle (2*d))=V (x:AddCircle (2*d))
    rw [h₁,h₂,h₃,h₄]
    unfold F mode
    rw [indicator_of_mem hx,circle_character_cosine d]
    push_cast
    ring
  change AddCircle.fourierBasis.repr U k=0
  rw [AddCircle.fourierBasis_repr,h,congrFun (AddCircle.fourierCoeff_congr_ae hP.coeFn_toLp) k]
  have hI₁ : Integrable (AddCircle.fourier (T:=2*d) (n:ℤ)) AddCircle.haarAddCircle :=
    (AddCircle.fourier (n:ℤ) : C(AddCircle (2*d),ℂ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI₂ : Integrable (AddCircle.fourier (T:=2*d) (-(n:ℤ))) AddCircle.haarAddCircle :=
    (AddCircle.fourier (-(n:ℤ)) : C(AddCircle (2*d),ℂ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold F
  rw [AddCircle.fourierCoeff_const_mul]
  change _ * AddCircle.fourierCoeff (((AddCircle.fourier (T:=2*d) (n:ℤ)) : AddCircle (2*d)→ℂ)+
    ((AddCircle.fourier (T:=2*d) (-(n:ℤ))) : AddCircle (2*d)→ℂ)) k = 0
  rw [congrFun (AddCircle.fourierCoeff_add hI₁ hI₂) k,
    Pi.add_apply,AddCircle.fourierCoeff_fourier,AddCircle.fourierCoeff_fourier]
  have hPos : k ≠ (n:ℤ) := by intro h; subst k; simp at hk
  have hNeg : k ≠ -(n:ℤ) := by intro h; subst k; simp at hk
  simp [Pi.single_eq_of_ne hPos, Pi.single_eq_of_ne hNeg]

private theorem head_series_high {N : ℕ} (u : GraphState)
    (hu : u∈head d (N+1)) (k : ℤ) (hk : N<k.natAbs) : graphCellSeries d u k=0 := by
  change u∈Submodule.span ℝ (Set.range fun i:Fin (N+1) => modeL2 d i.val) at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact mode_series_high d i.val k (by omega)
  | zero => rw [map_zero]; rfl
  | add x y _ _ hx hy =>
    rw [map_add]
    change graphCellSeries d x k+graphCellSeries d y k=0
    rw [hx,hy,add_zero]
  | smul c x _ hx =>
    rw [map_smul]
    change c • (graphCellSeries d x k) = 0
    rw [hx,smul_zero]

theorem cellOperator_series_high_reduce {N : ℕ} (U : Matrix (Fin (N+1)) (Fin (N+1)) ℚ)
    (W : Fin (N+1)→ℝ) (u : GraphState) (i : ℤ) (hi : N < i.natAbs) :
    graphCellSeries d (cellOperator hd.out U W u) i =
      graphCellSeries d (tailMultiplier d W u) i := by
  let K := head d (N+1)
  let y := tailMultiplier d W u
  let a := onHead hd.out (matrixCLM (normalizedMatrix U)) (K.orthogonalProjectionOnto u)
  let b := K.orthogonalProjectionOnto y
  change graphCellSeries d (a.1+(y-b.1)) i = graphCellSeries d y i
  rw [map_add,map_sub]
  change graphCellSeries d a.1 i+(graphCellSeries d y i-graphCellSeries d b.1 i)=_
  rw [head_series_high d a.1 a.2 i hi,head_series_high d b.1 b.2 i hi,zero_add,sub_zero]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
