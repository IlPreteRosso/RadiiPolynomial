import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CellMaps
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Plancherel
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.WaveComparison

noncomputable section
open MeasureTheory Set Complex ContinuousLinearMap
open scoped ENNReal ComplexConjugate

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

variable {T : ℝ} [Fact (0 < T)]

private def circleReflect (u : CircleL2 (T:=T)) : CircleL2 (T:=T) :=
  Lp.compMeasurePreserving (fun x : AddCircle T => -x)
    (Measure.measurePreserving_neg AddCircle.haarAddCircle) u

private def circleConjugate (u : CircleL2 (T:=T)) : CircleL2 (T:=T) :=
  ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 AddCircle.haarAddCircle) u

private theorem circleReflect_ae (u : CircleL2 (T:=T)) :
    (circleReflect u : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle] (fun x => u (-x)) :=
  Lp.coeFn_compMeasurePreserving u (Measure.measurePreserving_neg AddCircle.haarAddCircle)

private theorem circleConjugate_ae (u : CircleL2 (T:=T)) :
    (circleConjugate u : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle] (fun x => conj (u x)) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL u

theorem fourierCoeff_reflect (u : CircleL2 (T:=T)) (k : ℤ) :
    AddCircle.fourierCoeff (circleReflect u) k = AddCircle.fourierCoeff u (-k) := by
  rw [congrFun (AddCircle.fourierCoeff_congr_ae (circleReflect_ae u)) k]
  unfold AddCircle.fourierCoeff
  rw [← (Measure.measurePreserving_neg (@AddCircle.haarAddCircle T _)).integral_comp
    (Homeomorph.neg (AddCircle T)).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  simp only [neg_neg,AddCircle.fourier_apply,smul_neg,neg_smul]

theorem fourierCoeff_conjugate (u : CircleL2 (T:=T)) (k : ℤ) :
    AddCircle.fourierCoeff (circleConjugate u) k = conj (AddCircle.fourierCoeff u (-k)) := by
  rw [congrFun (AddCircle.fourierCoeff_congr_ae (circleConjugate_ae u)) k]
  unfold AddCircle.fourierCoeff
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [neg_neg,smul_eq_mul,map_mul,← AddCircle.fourier_neg]

private theorem circle_eq_of_coeff_eq {u v : CircleL2 (T:=T)}
    (h : ∀ k, AddCircle.fourierCoeff u k=AddCircle.fourierCoeff v k) : u=v := by
  apply AddCircle.fourierBasis.repr.injective
  ext k
  exact (AddCircle.fourierBasis_repr _ _).trans ((h k).trans (AddCircle.fourierBasis_repr _ _).symm)

theorem real_even_ae_of_coeff (u : CircleL2 (T:=T))
    (he : ∀ k, AddCircle.fourierCoeff u (-k) = AddCircle.fourierCoeff u k)
    (hr : ∀ k, conj (AddCircle.fourierCoeff u k) = AddCircle.fourierCoeff u k) :
    (fun x => u (-x)) =ᵐ[AddCircle.haarAddCircle] (u : AddCircle T → ℂ) ∧
    (fun x => conj (u x)) =ᵐ[AddCircle.haarAddCircle] (u : AddCircle T → ℂ) := by
  have h₁ : circleReflect u = u :=
    circle_eq_of_coeff_eq (fun k => by rw [fourierCoeff_reflect,he])
  have h₂ : circleConjugate u = u :=
    circle_eq_of_coeff_eq (fun k => by rw [fourierCoeff_conjugate,hr,he])
  have hR := circleReflect_ae u
  have hC := circleConjugate_ae u
  rw [h₁] at hR
  rw [h₂] at hC
  exact ⟨hR.symm,hC.symm⟩

variable (d : ℝ) [hd : Fact (0<d)]
local instance : Fact (0 < 2*d) := ⟨by linarith [hd.out]⟩

omit hd in
private theorem neg_preserves_cell :
    QuasiMeasurePreserving (fun x : ℝ => -x) (volume.restrict (Ioo (-d) d)) (volume.restrict (Ioo (-d) d)) := by
  apply (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.restrict
  intro x hx
  constructor <;> linarith [hx.1,hx.2]

theorem restrictToCell_even_real (u : GraphState) :
    let U := restrictToCell d (embedL2 u.1)
    (∀ k, AddCircle.fourierCoeff U (-k) = AddCircle.fourierCoeff U k) ∧
    (∀ k, conj (AddCircle.fourierCoeff U k) = AddCircle.fourierCoeff U k) := by
  let v := embedL2 u.1
  let U := restrictToCell d v
  have hU := restrictToCell_pullback d v
  have hAc : volume.restrict (Ioo (-d) d) ≪ (volume : Measure ℝ) :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hV := hAc.ae_eq (embedL2_ae u.1)
  have hVe := hAc.ae_eq (graphState_even u)
  have hRp : circleReflect U = U := by
    apply restrictToCell_pullback_faithful d
    have hReflect := cellPullback_ae d (circleReflect_ae U)
    have hVn := (neg_preserves_cell d).ae_eq_comp hV
    have hn := (neg_preserves_cell d).ae_eq_comp hU
    filter_upwards [hReflect,hU,hV,hVe,hVn,hn] with x h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁,h₂]
    have hC : -(x : AddCircle (2*d)) = ((-x:ℝ):AddCircle (2*d)) :=
      (QuotientAddGroup.mk_neg _ x).symm
    rw [hC]
    change U ((-x:ℝ):AddCircle (2*d)) = _
    rw [show U ((-x:ℝ):AddCircle (2*d)) = v (-x) from h₆]
    rw [show v (-x) = (u.1 (-x):ℂ) from h₅, show v x = (u.1 x:ℂ) from h₃,h₄]
  have hCp : circleConjugate U = U := by
    apply restrictToCell_pullback_faithful d
    have hConj := cellPullback_ae d (circleConjugate_ae U)
    filter_upwards [hConj,hU,hV] with x h₁ h₂ h₃
    rw [h₁,h₂,h₃,Complex.conj_ofReal]
  change _ ∧ _
  constructor
  · intro k; rw [← fourierCoeff_reflect,hRp]
  · intro k
    have h := fourierCoeff_conjugate U (-k)
    rw [hCp,neg_neg] at h
    exact h.symm.trans (by rw [← fourierCoeff_reflect,hRp])

theorem extendCell_even_real (u : CellL2 d)
    (he : ∀ k, AddCircle.fourierCoeff u (-k) = AddCircle.fourierCoeff u k)
    (hr : ∀ k, conj (AddCircle.fourierCoeff u k) = AddCircle.fourierCoeff u k) :
    embedL2 (realEvenProjection (extendCell d u)).1 = extendCell d u := by
  let v := extendCell d u
  obtain ⟨hE,hR⟩ := real_even_ae_of_coeff u he hr
  have hS : conjugateL2 v = v := by
    apply Lp.ext
    have hC := (ae_restrict_iff' measurableSet_Ioo).1 (cellPullback_ae d hR)
    filter_upwards [conjugateL2_ae v,extendCell_ae d u,hC] with x h₁ h₂ h₃
    rw [h₁,show v x = _ from h₂]
    by_cases hx : x ∈ Ioo (-d) d
    · simp only [indicator_of_mem hx]
      exact h₃ hx
    · simp [indicator_of_notMem hx]
  have hE' : complexReflect v = v := by
    apply Lp.ext
    have hP := (ae_restrict_iff' measurableSet_Ioo).1 (cellPullback_ae d hE)
    have hN := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (extendCell_ae d u)
    filter_upwards [complexReflect_ae v,extendCell_ae d u,hN,hP] with x h₁ h₂ h₃ h₄
    have h3 : v (-x) = (Ioo (-d) d).indicator (fun t : ℝ => u (t : AddCircle (2*d))) (-x) := h₃
    rw [h₁,show v x = _ from h₂,h3]
    have hx : -x ∈ Ioo (-d) d ↔ x ∈ Ioo (-d) d := by
      change (-d < -x ∧ -x < d) ↔ (-d < x ∧ x < d)
      constructor <;> rintro ⟨h₀,h₁⟩ <;> constructor <;> linarith
    by_cases h : x ∈ Ioo (-d) d
    · simp only [indicator_of_mem h,indicator_of_mem (hx.2 h)]
      rw [show ((-x:ℝ):AddCircle (2*d)) = -(x:AddCircle (2*d)) from QuotientAddGroup.mk_neg _ x]
      exact h₄ h
    · simp [h,hx]
  let r := realL2 v
  have hR' : reflectSpectral r = r := by
    apply Lp.ext
    have hA := realL2_ae v
    have hN := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp hA
    have hB := complexReflect_ae v
    rw [hE'] at hB
    filter_upwards [reflectSpectral_coeff r,hA,hN,hB] with x h₁ h₂ h₃ h₄
    rw [h₁,show r (-x) = (v (-x)).re from h₃,show r x=(v x).re from h₂,h₄]
  let u' : GraphState := ⟨r,sub_eq_zero.2 hR'⟩
  change embedL2 (evenAverage u'.1).1=v
  rw [evenAverage_restrict]
  exact embed_realL2_of_conj v hS

theorem restrictToCell_extendCell (u : CellL2 d) :
    restrictToCell d (extendCell d u) = u := by
  apply restrictToCell_pullback_faithful d
  have hAc : volume.restrict (Ioo (-d) d) ≪ (volume : Measure ℝ) :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have h := hAc.ae_eq (extendCell_ae d u)
  have hC : ∀ᵐ x : ℝ ∂volume.restrict (Ioo (-d) d), x ∈ Ioo (-d) d :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [restrictToCell_pullback d (extendCell d u),h,hC] with x h₁ h₂ hx
  rw [h₁,h₂,indicator_of_mem hx]

theorem restrictToCell_series_norm_sq (u : GraphState) :
    (2*d)*‖AddCircle.fourierBasis.repr (restrictToCell d (embedL2 u.1))‖^2 ≤ ‖u‖^2 := by
  rw [AddCircle.fourierBasis.repr.norm_map]
  exact (norm_restrictToCell_sq d (embedL2 u.1)).trans_eq (by rw [norm_embedL2]; rfl)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
