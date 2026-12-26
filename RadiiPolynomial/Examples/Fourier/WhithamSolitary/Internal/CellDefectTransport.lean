import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PeriodicTailReadback
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PeriodicGraphReadback

noncomputable section
open MeasureTheory Set Complex ContinuousLinearMap
open scoped ENNReal ComplexConjugate

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

def IsRealEvenSeries (v : SeriesL2) : Prop :=
  (∀ i : ℤ, v (-i)=v i) ∧ ∀ i : ℤ, conj (v i)=v i

theorem graphCellSeries_isRealEven (d : ℝ) [Fact (0<d)] (u : GraphState) :
    IsRealEvenSeries (graphCellSeries d u) :=
  ⟨graphCellSeries_even d u,graphCellSeries_real d u⟩

theorem IsRealEvenSeries.sub {v w : SeriesL2} (hv : IsRealEvenSeries v) (hw : IsRealEvenSeries w) :
    IsRealEvenSeries (v-w) := by
  constructor
  · intro i
    change v (-i)-w (-i)=v i-w i
    rw [hv.1,hw.1]
  · intro i
    change conj (v i-w i)=v i-w i
    rw [map_sub,hv.2,hw.2]

theorem even_extended_graphCellSeries (d : ℝ) [hd : Fact (0<d)] (x : SeriesL2)
    (hx : IsRealEvenSeries x) :
    letI : Fact (0<2*d) := ⟨by linarith [hd.out]⟩
    let R := (@AddCircle.fourierBasis (2*d) _).repr
    graphCellSeries d (realEvenProjection (extendCell d (R.symm x)))=x := by
  let : Fact (0<2*d) := ⟨by linarith [hd.out]⟩
  let R := (@AddCircle.fourierBasis (2*d) _).repr
  let u := R.symm x
  have hC (i : ℤ) : AddCircle.fourierCoeff u i=x i := by
    rw [← AddCircle.fourierBasis_repr]
    have h : R u = x := R.apply_symm_apply _
    exact congrArg (fun z : SeriesL2 => z i) h
  have he := extendCell_even_real d u (fun i => by rw [hC,hC,hx.1])
    (fun i => by rw [hC,hx.2])
  change R (restrictToCell d (embedL2 (realEvenProjection (extendCell d u)).1))=x
  rw [he,restrictToCell_extendCell]
  exact R.apply_symm_apply _

theorem even_extended_off_cell (d : ℝ) [hd : Fact (0<d)] (x : SeriesL2)
    (hx : IsRealEvenSeries x) :
    letI : Fact (0<2*d) := ⟨by linarith [hd.out]⟩
    let R := (@AddCircle.fourierBasis (2*d) _).repr
    ∀ᵐ t ∂volume, t ∉ Ioo (-d) d → (realEvenProjection (extendCell d (R.symm x))).1 t=0 := by
  let : Fact (0<2*d) := ⟨by linarith [hd.out]⟩
  let R := (@AddCircle.fourierBasis (2*d) _).repr
  let u := R.symm x
  have hC (i : ℤ) : AddCircle.fourierCoeff u i=x i := by
    rw [← AddCircle.fourierBasis_repr]
    have h : R u = x := R.apply_symm_apply _
    exact congrArg (fun z : SeriesL2 => z i) h
  have he := extendCell_even_real d u (fun i => by rw [hC,hC,hx.1])
    (fun i => by rw [hC,hx.2])
  let y := realEvenProjection (extendCell d u)
  change ∀ᵐ t ∂volume, t ∉ Ioo (-d) d → y.1 t=0
  filter_upwards [embedL2_ae y.1,extendCell_ae d u] with t h₁ h₂ ht
  have hE : embedL2 y.1 t=extendCell d u t := congrArg (fun z : ComplexL2 => z t) he
  rw [indicator_of_notMem ht] at h₂
  rw [hE,h₂] at h₁
  exact Complex.ofReal_eq_zero.1 h₁.symm

namespace WaveTerms
variable {m : GraphModel} {p : WaveData} {a s : ℝ} (P : WaveTerms m p a s)

def derivativeSeries : SeriesL2 →L[ℂ] SeriesL2 :=
  cellDerivative m p (by linarith [P.lift_lower]) P.symbol_gap

theorem cellActionReal_coeff_and_support
    (hD : ∀ x, IsRealEvenSeries x → IsRealEvenSeries (P.derivativeSeries x)) (u : GraphState) :
    letI : Fact (0 < (p.halfWidth:ℝ)) := ⟨Nat.cast_pos.2 P.width_pos⟩
    graphCellSeries p.halfWidth (P.cellActionReal u) =
      P.derivativeSeries (graphCellSeries p.halfWidth u) - graphCellSeries p.halfWidth u ∧
    (∀ᵐ t ∂volume, t ∉ Ioo (-(p.halfWidth:ℝ)) p.halfWidth → (P.cellActionReal u).1 t=0) := by
  let d : ℝ := p.halfWidth
  let : Fact (0<d) := ⟨Nat.cast_pos.2 P.width_pos⟩
  let : Fact (0<2*d) := ⟨by have := (show Fact (0<d) from inferInstance).out; positivity⟩
  let v := graphCellSeries d u
  let x := P.derivativeSeries v-v
  have hv : IsRealEvenSeries v := graphCellSeries_isRealEven d u
  have hx : IsRealEvenSeries x := (hD v hv).sub hv
  have he := P.cellActionReal_series u
  change P.cellActionReal u = realEvenProjection
    (extendCell d ((@AddCircle.fourierBasis (2*d) _).repr.symm x)) at he
  change graphCellSeries d (P.cellActionReal u)=x ∧ _
  rw [he]
  exact ⟨even_extended_graphCellSeries d x hx,even_extended_off_cell d x hx⟩

/-- The same periodic defect bound transfers from the real-even bilateral
series to the physical line. The factor (2d) cancels from both norms.
The stored block acts identically off the cell. -/
theorem physical_defect_of_series (U : Matrix (Fin (p.order+1)) (Fin (p.order+1)) ℚ)
    (W : Fin (p.order+1)→ℝ) (B : SeriesL2 →L[ℂ] SeriesL2)
    (hD : ∀ x, IsRealEvenSeries x → IsRealEvenSeries (P.derivativeSeries x))
    (hB : ∀ x, IsRealEvenSeries x → ∀ i : ℤ,
      B x i = if hi : i.natAbs < p.order+1 then
        ∑ j : Fin (p.order+1), (U ⟨i.natAbs,hi⟩ j:ℂ)*x (j.val:ℤ)
      else
        ∑ r∈Finset.Icc (-(p.order:ℤ)) (p.order:ℤ), evenWeightCoeff W r*x (i-r))
    {Z : ℝ} (hZ₀ : 0 ≤ Z)
    (hZ : ∀ x, IsRealEvenSeries x → ‖x-B (P.derivativeSeries x)‖ ≤ Z*‖x‖) :
    ‖ContinuousLinearMap.id ℝ GraphState -
      (cellOperator (Nat.cast_pos.2 P.width_pos) U W).comp
        (ContinuousLinearMap.id ℝ GraphState + P.cellActionReal)‖ ≤ Z := by
  let d : ℝ := p.halfWidth
  let : Fact (0<d) := ⟨Nat.cast_pos.2 P.width_pos⟩
  let : Fact (0<2*d) := ⟨by have := (show Fact (0<d) from inferInstance).out; positivity⟩
  let R := graphCellSeries d
  let C := cellOperator (d:=d) (Nat.cast_pos.2 P.width_pos) U W
  let Q := P.cellActionReal
  let D := P.derivativeSeries
  have hCB (y : GraphState) : R (C y)=B (R y) := by
    ext i
    rw [hB _ (graphCellSeries_isRealEven d y)]
    exact cellOperator_series_all d U W y i
  apply opNorm_le_bound _ hZ₀
  intro u
  let x := R u
  let y := u+Q u
  let e := u-C y
  have hs := P.cellActionReal_coeff_and_support hD u
  have hS : R y=D x := by
    unfold y
    rw [map_add]
    have h₁ : R (Q u)=D x-x := hs.1
    rw [h₁]
    abel
  have hE : R e = x-B (D x) := by
    unfold e
    rw [map_sub,hCB,hS]
  have hz : ∀ᵐ t ∂volume, t∉Ioo (-d) d → e.1 t=0 := by
    have hCO := cellOperator_off_cell (d:=d) (Nat.cast_pos.2 P.width_pos) U W y
    have hQO : ∀ᵐ t ∂volume, t∉Ioo (-d) d → (Q u).1 t=0 := hs.2
    filter_upwards [hCO,hQO,Lp.coeFn_add u.1 (Q u).1,Lp.coeFn_sub u.1 (C y).1]
      with t h₁ h₂ h₃ h₄ ht
    change (u.1-(C y).1 : SpectralL2) t=0
    rw [h₄]
    change u.1 t-(C y).1 t=0
    rw [show (C y).1 t=y.1 t from h₁ ht]
    change u.1 t-(u.1+(Q u).1 : SpectralL2) t=0
    rw [h₃]
    change u.1 t-(u.1 t+(Q u).1 t)=0
    rw [h₂ ht,add_zero,sub_self]
  change ‖e‖ ≤ Z*‖u‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hZ₀ (norm_nonneg _))).1
  rw [graphCellSeries_norm_sq_eq_of_supported d e hz,hE,mul_pow]
  have H := pow_le_pow_left₀ (norm_nonneg _) (hZ x (graphCellSeries_isRealEven d u)) 2
  rw [mul_pow] at H
  have hPos : 0 ≤ 2*d := by have := (show Fact (0<d) from inferInstance).out; positivity
  calc
    _ ≤ (2*d)*(Z^2*‖x‖^2) := mul_le_mul_of_nonneg_left H hPos
    _ = Z^2*((2*d)*‖x‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (restrictToCell_series_norm_sq d u) (sq_nonneg _)

end WaveTerms
end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
