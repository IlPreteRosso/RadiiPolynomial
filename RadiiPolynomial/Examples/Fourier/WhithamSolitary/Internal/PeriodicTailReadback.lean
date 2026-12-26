import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CosineCellSeries

noncomputable section
open MeasureTheory Set Complex ContinuousLinearMap
open scoped ENNReal ComplexConjugate

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

variable (d : ℝ) [hd : Fact (0 < d)]
local instance : Fact (0 < 2*d) := ⟨by linarith [hd.out]⟩

def evenWeightCoeff {N : ℕ} (W : Fin (N+1)→ℝ) (r : ℤ) : ℂ :=
  if h : r.natAbs<N+1 then (W ⟨r.natAbs,h⟩:ℂ) else 0

def evenWeightOnCircle {N : ℕ} (W : Fin (N+1)→ℝ) (t : AddCircle (2*d)) : ℂ :=
  ∑ r ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), evenWeightCoeff W r*AddCircle.fourier r t

theorem evenWeightOnCircle_coe {N : ℕ} (W : Fin (N+1)→ℝ) (x : ℝ) :
    evenWeightOnCircle d W (x : AddCircle (2*d)) = (cosineTable d W x:ℂ) := by
  unfold evenWeightOnCircle cosineTable
  rw [sum_bilateral_split]
  push_cast
  apply Finset.sum_congr rfl
  intro n _
  have hP : evenWeightCoeff W (n.val:ℤ) = (W n:ℂ) := by
    simp [evenWeightCoeff, n.isLt]
  have hN : evenWeightCoeff W (-(n.val:ℤ)) = (W n:ℂ) := by
    simp [evenWeightCoeff,n.isLt]
  rw [hP,hN,←mul_add,circle_character_cosine d]
  unfold cellCos cellFrequency
  simp only [Int.cast_natCast]
  split_ifs <;> push_cast <;> ring

theorem tailMultiplier_series {N : ℕ} (W : Fin (N+1)→ℝ) (u : GraphState) (i : ℤ) :
    graphCellSeries d (tailMultiplier d W u) i =
      ∑ r ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), evenWeightCoeff W r*graphCellSeries d u (i-r) := by
  let v := restrictToCell d (embedL2 u.1)
  let y := tailMultiplier d W u
  let w := restrictToCell d (embedL2 y.1)
  let g := evenWeightOnCircle d W
  have hc : Continuous g := by unfold g evenWeightOnCircle; fun_prop
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hCv (x : AddCircle (2*d)) := hC x (mem_univ _)
  have hC₀ : 0≤C := (norm_nonneg (g 0)).trans (hCv 0)
  let M : CellL2 d →L[ℂ] CellL2 d := mulOperator g hc.measurable C hC₀ hCv
  have hR : w=M v := by
    apply restrictToCell_pullback_faithful d
    have hAc : volume.restrict (Ioo (-d) d) ≪ (volume : Measure ℝ) :=
      Measure.absolutelyContinuous_of_le Measure.restrict_le_self
    have hU := hAc.ae_eq (embedL2_ae u.1)
    have hY := hAc.ae_eq (embedL2_ae y.1)
    have hM := cellPullback_ae d (mulOperator_coeff g hc.measurable C hC₀ hCv v)
    have hV := restrictToCell_pullback d (embedL2 u.1)
    have hW := restrictToCell_pullback d (embedL2 y.1)
    have hE : (fun x => y.1 x) =ᵐ[volume] fun x => tailWeight d W x*u.1 x :=
      evenMultiplier_ae (tailWeight d W) (tailWeight_measurable d W)
        (tailWeight_even d W) (tailBound W) (tailWeight_bounded d W) u
    filter_upwards [hM,hV,hW,hU,hY,hAc.ae_eq hE,
      ae_restrict_mem (μ:=volume) (s:=Ioo (-d) d) measurableSet_Ioo] with x h₁ h₂ h₃ h₄ h₅ h₆ hx

    rw [h₁,h₂,h₃,h₄,h₅,h₆,tailWeight,ite_eq_left hx]
    unfold g
    rw [evenWeightOnCircle_coe d W,Complex.ofReal_mul]
  simp only [graphCellSeries_coeff]
  change AddCircle.fourierCoeff w i = ∑ r∈_, evenWeightCoeff W r*AddCircle.fourierCoeff v (i-r)
  rw [hR,congrFun (AddCircle.fourierCoeff_congr_ae (mulOperator_coeff g hc.measurable C hC₀ hCv v)) i]
  exact finite_modes_fourierCoeff _ (evenWeightCoeff W) id ((Lp.memLp v).integrable (by norm_num)) i

theorem cellOperator_series_high {N : ℕ} (U : Matrix (Fin (N+1)) (Fin (N+1)) ℚ)
    (W : Fin (N+1)→ℝ) (u : GraphState) (i : ℤ) (hi : N < i.natAbs) :
    graphCellSeries d (cellOperator hd.out U W u) i =
      ∑ r ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), evenWeightCoeff W r*graphCellSeries d u (i-r) :=
  (cellOperator_series_high_reduce d U W u i hi).trans (tailMultiplier_series d W u i)

theorem cellOperator_series_all {N : ℕ} (U : Matrix (Fin (N+1)) (Fin (N+1)) ℚ)
    (W : Fin (N+1)→ℝ) (u : GraphState) (i : ℤ) :
    graphCellSeries d (cellOperator hd.out U W u) i =
      if hi : i.natAbs < N+1 then
        ∑ j : Fin (N+1), (U ⟨i.natAbs,hi⟩ j:ℂ)*graphCellSeries d u (j.val:ℤ)
      else
        ∑ r ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), evenWeightCoeff W r*graphCellSeries d u (i-r) := by
  by_cases hi : i.natAbs<N+1
  · rw [dite_eq_left hi]
    have h := cellOperator_series_head d U W u ⟨i.natAbs,hi⟩
    change graphCellSeries d (cellOperator hd.out U W u) (i.natAbs:ℤ) = _ at h
    rw [Int.natCast_natAbs] at h
    by_cases hI : 0 ≤ i
    · rwa [abs_of_nonneg hI] at h
    · rwa [abs_of_nonpos (le_of_not_ge hI),graphCellSeries_even] at h
  · rw [dite_eq_right hi]
    exact cellOperator_series_high d U W u i (by omega)

theorem graphCellSeries_norm_sq_eq_of_supported (u : GraphState)
    (h : ∀ᵐ x ∂volume, x∉Ioo (-d) d → u.1 x=0) :
    ‖u‖^2 = (2*d)*‖graphCellSeries d u‖^2 := by
  let U := embedL2 u.1
  let v := restrictToCell d U
  have he : extendCell d v=U := by
    apply Lp.ext
    have hv := (ae_restrict_iff' measurableSet_Ioo).1 (restrictToCell_pullback d U)
    filter_upwards [extendCell_ae d v,hv,h,embedL2_ae u.1] with x h₁ h₂ h₃ h₄
    rw [h₁]
    by_cases hx : x∈Ioo (-d) d
    · rw [indicator_of_mem hx]
      exact h₂ hx
    · rw [indicator_of_notMem hx,h₄,h₃ hx]
      simp
  have hN := norm_extendCell_sq d v
  rw [he] at hN
  rw [norm_embedL2] at hN
  change ‖u.1‖^2 = (2*d)*‖(@AddCircle.fourierBasis (2*d) _).repr v‖^2
  rw [AddCircle.fourierBasis.repr.norm_map]
  exact hN

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
