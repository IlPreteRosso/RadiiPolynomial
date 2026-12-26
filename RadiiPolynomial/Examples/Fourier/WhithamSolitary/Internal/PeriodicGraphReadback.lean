import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.WaveComparison
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PeriodicProfiles
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SignedSum
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CellSeries

noncomputable section
open MeasureTheory Set Complex ContinuousLinearMap
open scoped ENNReal

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

namespace WaveTerms
variable {m : GraphModel} {p : WaveData} {a s : ℝ} (P : WaveTerms m p a s)
include P

theorem circleProfile_bound (k : CenterTerm) (t : AddCircle (2*(p.halfWidth:ℝ))) :
    ‖circleProfile m p k t‖ ≤ P.amplitudeBound k := by
  have : Fact (0 < 2*(p.halfWidth:ℝ)) := ⟨by have h : (0:ℝ)<p.halfWidth := Nat.cast_pos.2 P.width_pos; positivity⟩
  let x := AddCircle.equivIoc (2*(p.halfWidth:ℝ)) (-(p.halfWidth:ℝ)) t
  rw [← AddCircle.coe_equivIoc (y:=t) (a:=-(p.halfWidth:ℝ)), circleProfile_coe m p P.width_pos,
    ← P.profile k]
  exact P.amplitude k _

def circleProfileMult (k : CenterTerm) :
    letI : Fact (0 < (p.halfWidth:ℝ)) := ⟨Nat.cast_pos.2 P.width_pos⟩
    CellL2 (p.halfWidth:ℝ) →L[ℂ] CellL2 (p.halfWidth:ℝ) :=
  letI : Fact (0 < 2*(p.halfWidth:ℝ)) :=
    ⟨by have h : (0:ℝ)<p.halfWidth := Nat.cast_pos.2 P.width_pos; positivity⟩
  mulOperator (circleProfile m p k) (circleProfile_continuous m p k).measurable
    (P.amplitudeBound k) (P.amplitude_nonneg k) (P.circleProfile_bound k)

def circleWindowTerm (k : CenterTerm) :
    letI : Fact (0 < (p.halfWidth:ℝ)) := ⟨Nat.cast_pos.2 P.width_pos⟩
    CellL2 (p.halfWidth:ℝ) →L[ℂ] CellL2 (p.halfWidth:ℝ) :=
  letI : Fact (0 < 2*(p.halfWidth:ℝ)) := ⟨by have h : (0:ℝ)<p.halfWidth := Nat.cast_pos.2 P.width_pos; positivity⟩
  (P.circleProfileMult k).comp (periodicMultiplier (fun k' => fullAngularTerm m k ((k':ℝ)/(2*p.halfWidth)))
    1201 (by norm_num) (fun _ => P.fullAngular_bound k _))

def circleWindowSum :
    letI : Fact (0 < (p.halfWidth:ℝ)) := ⟨Nat.cast_pos.2 P.width_pos⟩
    CellL2 (p.halfWidth:ℝ) →L[ℂ] CellL2 (p.halfWidth:ℝ) :=
  P.circleWindowTerm .zero+P.circleWindowTerm .first+P.circleWindowTerm .second

theorem profileMult_extendCell (k : CenterTerm) :
    letI : Fact (0 < (p.halfWidth:ℝ)) := ⟨Nat.cast_pos.2 P.width_pos⟩
    ∀ v : CellL2 (p.halfWidth:ℝ),
      P.profileMultiplier k (extendCell p.halfWidth v) =
        extendCell p.halfWidth (P.circleProfileMult k v) := by
  let d : ℝ := p.halfWidth
  let : Fact (0 < d) := ⟨Nat.cast_pos.2 P.width_pos⟩
  let : Fact (0 < 2*d) := ⟨by have := (show Fact (0<d) from inferInstance).out; positivity⟩
  intro v
  let z := P.circleProfileMult k v
  let A := P.profileMultiplier k
  have hB : (z : AddCircle (2*d)→ℂ) =ᵐ[AddCircle.haarAddCircle] fun t => circleProfile m p k t*v t :=
    mulOperator_coeff (circleProfile m p k) (circleProfile_continuous m p k).measurable
      (P.amplitudeBound k) (P.amplitude_nonneg k) (P.circleProfile_bound k) v
  have hb := (ae_restrict_iff' measurableSet_Ioo).1 (cellPullback_ae d hB)
  have hv : Measurable (fun x => (actualTermProfile k p x:ℂ)) :=
    (Complex.continuous_ofReal.comp (actualTermProfile_continuous k p)).measurable
  have hImm := mulOperator_coeff (windowWeight d (fun x => (actualTermProfile k p x:ℂ)))
    (windowWeight_measurable d hv) (P.amplitudeBound k) (P.amplitude_nonneg k)
    (windowWeight_norm_le d (P.amplitude_nonneg k) (P.amplitude k)) (extendCell d v)
  apply Lp.ext
  filter_upwards [hImm,hb,extendCell_ae d v,extendCell_ae d z] with x h₁ h₂ h₃ h₄
  change (A (extendCell d v)) x = extendCell d z x
  rw [show (A (extendCell d v)) x = _ from h₁,h₃,h₄]
  by_cases hx : x∈Ioo (-d) d
  · simp only [windowWeight,indicator_of_mem hx]
    rw [h₂ hx,circleProfile_coe m p P.width_pos,← P.profile k]
  · simp [windowWeight,hx]

theorem cellSum_readback (u : ComplexL2) :
    letI : Fact (0 < (p.halfWidth:ℝ)) := ⟨Nat.cast_pos.2 P.width_pos⟩
    P.cellSum u = extendCell p.halfWidth (P.circleWindowSum (restrictToCell p.halfWidth u)) := by
  let d : ℝ := p.halfWidth
  let : Fact (0 < d) := ⟨Nat.cast_pos.2 P.width_pos⟩
  let v := restrictToCell d u
  have hTerm (k : CenterTerm) : P.cellTerm k u = extendCell d (P.circleWindowTerm k v) :=
    P.profileMult_extendCell k _
  change P.cellTerm .zero u + P.cellTerm .first u + P.cellTerm .second u =
    extendCellCLM d (P.circleWindowTerm .zero v+P.circleWindowTerm .first v+P.circleWindowTerm .second v)
  rw [hTerm,hTerm,hTerm,map_add,map_add]
  rfl

private theorem circleTerm_coeff {k : CenterTerm} :
    letI : Fact (0 < (p.halfWidth:ℝ)) := ⟨Nat.cast_pos.2 P.width_pos⟩
    letI : Fact (0 < 2*(p.halfWidth:ℝ)) := ⟨by have h : (0:ℝ)<p.halfWidth := Nat.cast_pos.2 P.width_pos; positivity⟩
    ∀ (v : CellL2 (p.halfWidth:ℝ)) (i : ℤ),
    AddCircle.fourierCoeff (P.circleWindowTerm k v) i =
      ∑ n : Fin (p.order+1), centreHalfMode p n *
        (profileModeFactor m p.halfWidth k n.val *
            (fullAngularTerm m k ((((i-(n.val:ℤ)):ℤ):ℝ)/(2*p.halfWidth)) * AddCircle.fourierCoeff v (i-(n.val:ℤ))) +
          profileModeFactor m p.halfWidth k (-(n.val:ℤ)) *
            (fullAngularTerm m k ((((i+(n.val:ℤ)):ℤ):ℝ)/(2*p.halfWidth)) * AddCircle.fourierCoeff v (i+(n.val:ℤ)))) := by
  let d : ℝ := p.halfWidth
  let : Fact (0 < d) := ⟨Nat.cast_pos.2 P.width_pos⟩
  let : Fact (0 < 2*d) := ⟨by have := (show Fact (0<d) from inferInstance).out; positivity⟩
  intro v i
  let N := fun j : ℤ => fullAngularTerm m k ((j:ℝ)/(2*d))
  let w := periodicMultiplier N 1201 (by norm_num) (fun j => P.fullAngular_bound k _) v
  have hI : Integrable (w : AddCircle (2*d)→ℂ) AddCircle.haarAddCircle :=
    (Lp.memLp w).integrable (by norm_num)
  have hM := mulOperator_coeff (circleProfile m p k) (circleProfile_continuous m p k).measurable
    (P.amplitudeBound k) (P.amplitude_nonneg k) (P.circleProfile_bound k) w
  change AddCircle.fourierCoeff (P.circleProfileMult k w) i = _
  rw [show AddCircle.fourierCoeff (P.circleProfileMult k w) i =
    AddCircle.fourierCoeff (fun x => circleProfile m p k x*w x) i from congrFun (AddCircle.fourierCoeff_congr_ae hM) i]
  let c := centreHalfMode p
  let a := profileModeFactor m d k
  let f := fun x : AddCircle (2*d) => (∑ n : Fin (p.order+1), (c n*a n.val)*AddCircle.fourier n.val x)
  let g := fun x : AddCircle (2*d) => (∑ n : Fin (p.order+1), (c n*a (-(n.val:ℤ)))*AddCircle.fourier (-(n.val:ℤ)) x)
  have he : (fun x => circleProfile m p k x*w x) = (fun x => f x*w x)+(fun x => g x*w x) := by
    funext x
    unfold circleProfile f g c a d
    simp only [Pi.add_apply,← add_mul,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hFI : Integrable (fun x => f x*w x) AddCircle.haarAddCircle := by
    have hc : Continuous f := by unfold f; fun_prop
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact hI.bdd_mul hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => hC x (mem_univ _))
  have hGI : Integrable (fun x => g x*w x) AddCircle.haarAddCircle := by
    have hc : Continuous g := by unfold g; fun_prop
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact hI.bdd_mul hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => hC x (mem_univ _))
  rw [he,congrFun (AddCircle.fourierCoeff_add hFI hGI) i]
  change AddCircle.fourierCoeff (fun x => f x*w x) i + AddCircle.fourierCoeff (fun x => g x*w x) i = _
  unfold f g
  rw [finite_modes_fourierCoeff _ _ _ hI, finite_modes_fourierCoeff _ _ _ hI,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  dsimp only [w]
  rw [periodicMultiplier_coeff,periodicMultiplier_coeff,sub_neg_eq_add]
  unfold c a N d
  simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast]
  ring

omit P in
private theorem sample_frequency (d : ℝ) (hd : 0 < d) (j : ℤ) :
    frequency ((j:ℝ)/(2*d)) = cellFrequency d j := by unfold frequency cellFrequency; field_simp

private theorem three_profileModeFactors (i r : ℤ) :
    profileModeFactor m p.halfWidth .zero r*fullAngularTerm m .zero (((i-r:ℤ):ℝ)/(2*p.halfWidth))+
      profileModeFactor m p.halfWidth .first r*fullAngularTerm m .first (((i-r:ℤ):ℝ)/(2*p.halfWidth))+
      profileModeFactor m p.halfWidth .second r*fullAngularTerm m .second (((i-r:ℤ):ℝ)/(2*p.halfWidth)) =
      2*(((lambdaAt (alpha m p) i/(cellEll m p (i-r)*lambdaAt (alpha m p) (i-r)):ℝ):ℂ)) := by
  let d : ℝ := p.halfWidth
  have hd : 0 < d := Nat.cast_pos.2 P.width_pos
  let ξ : ℝ := ((i-r:ℤ):ℝ)/(2*d)
  let liftJ := RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift m.lift ξ
  let e := (whithamSymbol m.surfaceTension (frequency ξ)-m.speed)
  have hFreq : frequency ξ = cellFrequency d (i-r) := sample_frequency d hd _
  have hliftJ : liftJ = lambdaAt (alpha m p) (i-r) := by
    rw [lambda_signed]
    unfold liftJ RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift
    rw [← hFreq]
    rfl
  have hAdd : cellFrequency d i = cellFrequency d (i-r)+cellFrequency d r := by
    unfold cellFrequency
    push_cast
    ring
  have eCell : cellEll m p (i-r) = e := by
    change whithamSymbol m.surfaceTension (cellFrequency d (i-r))-m.speed = _
    rw [← hFreq]
  have hc : cellFrequency d i = frequency ξ+cellFrequency d r := by rwa [← hFreq] at hAdd
  change profileModeFactor m d .zero r*fullAngularTerm m .zero ξ+
    profileModeFactor m d .first r*fullAngularTerm m .first ξ+
    profileModeFactor m d .second r*fullAngularTerm m .second ξ = _
  rw [fullAngular_first, fullAngular_second_lift _ P.tension_nonneg (by linarith [P.lift_lower])]
  let q := cellFrequency d r
  let j := frequency ξ
  let z := fullAngularTerm m .zero ξ
  change (2*(m.lift:ℂ)*(q:ℂ)^2)*z+
    ((-4)*(m.lift:ℂ)*Complex.I*(q:ℂ))*(Complex.I*(j:ℂ)*z)+
    2*((liftJ:ℂ)*z)=_
  have hI : Complex.I*Complex.I=(-1:ℂ) := by rw [← pow_two,Complex.I_sq]
  have hLift : (liftJ:ℂ) = 1+(m.lift:ℂ)*(j:ℂ)^2 := by
    unfold liftJ RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift j frequency
    push_cast
    ring
  calc
    _ = 2*(1+(m.lift:ℂ)*((j:ℂ)+(q:ℂ))^2)*z := by
      rw [hLift]
      linear_combination (-4)*(m.lift:ℂ)*(q:ℂ)*(j:ℂ)*z*hI
    _ = 2*(lambdaAt (alpha m p) i:ℂ)*z := by
      rw [lambda_signed, hc]
      push_cast
      ring
    _ = _ := by
      have hZ : z=((e:ℂ)*(liftJ:ℂ))⁻¹ := by
        unfold z e liftJ
        rw [fullAngular_zero m P.tension_nonneg,Complex.ofReal_sub]
      rw [hZ, eCell, ← hliftJ]
      push_cast
      ring

omit P in
theorem half_centerCoeff (n : Fin (p.order+1)) :
    centreHalfMode p n =
      (if n.val=0 then (1/2:ℂ) else 1)*centerCoeff p n.val := by
  unfold centreHalfMode centerCoeff
  simp only [Int.natAbs_natCast, storedCenter, dite_eq_left n.isLt,Fin.eta]
  by_cases hn : n.val=0 <;> simp [WaveData.cosineMultiplicity,hn]; ring

omit P in
theorem centerCoeff_neg (p : WaveData) (r : ℤ) : centerCoeff p (-r)=centerCoeff p r := by
  simp [centerCoeff]

omit P in
private theorem fourierCoeff_l2_add {T : ℝ} [Fact (0<T)] (u v : CircleL2 (T:=T)) (i : ℤ) :
    AddCircle.fourierCoeff (u+v) i = AddCircle.fourierCoeff u i + AddCircle.fourierCoeff v i := by
  simp only [← AddCircle.fourierBasis_repr,map_add]
  rfl

theorem circleWindowSum_coeff :
    letI : Fact (0 < (p.halfWidth:ℝ)) := ⟨Nat.cast_pos.2 P.width_pos⟩
    letI : Fact (0 < 2*(p.halfWidth:ℝ)) := ⟨by have h : (0:ℝ)<p.halfWidth := Nat.cast_pos.2 P.width_pos; positivity⟩
    ∀ (v : CellL2 (p.halfWidth:ℝ)) (i : ℤ),
      AddCircle.fourierCoeff (P.circleWindowSum v) i =
        cellDerivative m p (by linarith [P.lift_lower]) P.symbol_gap
          (AddCircle.fourierBasis.repr v) i - AddCircle.fourierCoeff v i := by
  let d : ℝ := p.halfWidth
  let : Fact (0 < d) := ⟨Nat.cast_pos.2 P.width_pos⟩
  let : Fact (0 < 2*d) := ⟨by have := (show Fact (0<d) from inferInstance).out; positivity⟩
  intro v i
  let C := cellDerivative m p (by linarith [P.lift_lower]) P.symbol_gap
  let f := fun r : ℤ => 2 * centerCoeff p r *
    ((lambdaAt (alpha m p) i/(cellEll m p (i-r)*lambdaAt (alpha m p) (i-r)):ℝ):ℂ) *
    AddCircle.fourierCoeff v (i-r)
  have hC : C (AddCircle.fourierBasis.repr v) i - AddCircle.fourierCoeff v i = ∑ r∈band p, f r := by
    unfold C
    rw [cellDerivative_coeff]
    simp only [AddCircle.fourierBasis_repr]
    change AddCircle.fourierCoeff v i+(∑ r∈band p, f r)-AddCircle.fourierCoeff v i=_
    ring
  rw [hC]
  unfold band
  rw [sum_bilateral_split]
  change AddCircle.fourierCoeff (P.circleWindowTerm .zero v+P.circleWindowTerm .first v+P.circleWindowTerm .second v) i = _
  simp only [fourierCoeff_l2_add,P.circleTerm_coeff]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  let r : ℤ := n.val
  have hp := P.three_profileModeFactors i r
  have hn := P.three_profileModeFactors i (-r)
  rw [sub_neg_eq_add] at hn
  unfold f
  rw [centerCoeff_neg p, half_centerCoeff,sub_neg_eq_add]
  simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast,r] at hp hn ⊢
  linear_combination
    ((if n.val=0 then (1/2:ℂ) else 1)*centerCoeff p r)*
      (hp*AddCircle.fourierCoeff v (i-r) + hn*AddCircle.fourierCoeff v (i+r))

theorem cellActionReal_series (u : GraphState) :
    letI : Fact (0 < (p.halfWidth:ℝ)) := ⟨Nat.cast_pos.2 P.width_pos⟩
    letI : Fact (0 < 2*(p.halfWidth:ℝ)) := ⟨by have h : (0:ℝ)<p.halfWidth := Nat.cast_pos.2 P.width_pos; positivity⟩
    let v := restrictToCell p.halfWidth (embedL2 u.1)
    let R := (@AddCircle.fourierBasis (2*(p.halfWidth:ℝ)) _).repr
    let D := cellDerivative m p (by linarith [P.lift_lower]) P.symbol_gap
    P.cellActionReal u = realEvenProjection (extendCell p.halfWidth (R.symm (D (R v)-R v))) := by
  let d : ℝ := p.halfWidth
  let : Fact (0 < d) := ⟨Nat.cast_pos.2 P.width_pos⟩
  let : Fact (0 < 2*d) := ⟨by have := (show Fact (0<d) from inferInstance).out; positivity⟩
  let v := restrictToCell d (embedL2 u.1)
  let R := (@AddCircle.fourierBasis (2*d) _).repr
  let D := cellDerivative m p (by linarith [P.lift_lower]) P.symbol_gap
  change realEvenProjection (P.cellSum (embedL2 u.1)) =
    realEvenProjection (extendCell d (R.symm (D (R v)-R v)))
  rw [P.cellSum_readback]
  congr 2
  apply R.injective
  rw [R.apply_symm_apply]
  ext i
  change R (P.circleWindowSum v) i = D (R v) i - R v i
  rw [show R (P.circleWindowSum v) i = AddCircle.fourierCoeff (P.circleWindowSum v) i from AddCircle.fourierBasis_repr _ _,
    show R v i = AddCircle.fourierCoeff v i from AddCircle.fourierBasis_repr _ _]
  exact P.circleWindowSum_coeff v i

end WaveTerms
end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
