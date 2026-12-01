import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.FiniteProducts
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.LocalResidual

noncomputable section
open MeasureTheory Set Complex

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

/-- On a symmetric cell the coefficient of an even real profile is its
cosine coefficient, without an extra positive-mode factor. -/
theorem periodCoeff_even_real {d : ℝ} (hd : 0 < d) {f : ℝ → ℝ}
    (hf : Continuous f) (he : Function.Even f) (k : ℤ) :
    periodCoeff hd (fun x => (f x : ℂ)) k = (cosineCoeff d f k : ℂ) := by
  let μ := (volume : Measure ℝ).restrict (Ioo (-d) d)
  let P := fun x : ℝ => Complex.exp (-Complex.I*((cellFrequency d k*x : ℝ) : ℂ))
  have hPc : Continuous (fun x => P x * (f x : ℂ)) :=
    (by unfold P; fun_prop : Continuous P).mul (Complex.continuous_ofReal.comp hf)
  have hI : Integrable (fun x => P x * (f x : ℂ)) μ :=
    hPc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hpR (x : ℝ) : (P x * (f x : ℂ)).re = cellCos d k x*f x := by
    simp [P,cellCos,Complex.mul_re,Complex.exp_re,Complex.mul_im]
  have hpI (x : ℝ) : (P x * (f x : ℂ)).im = -Real.sin (cellFrequency d k*x)*f x := by
    simp [P,Complex.mul_im,Complex.exp_im]
  have hR : (∫ x, P x * (f x : ℂ) ∂μ).re = ∫ x, cellCos d k x*f x ∂μ := by
    change Complex.reCLM (∫ x, P x * (f x : ℂ) ∂μ) = _
    rw [← Complex.reCLM.integral_comp_comm hI]
    exact integral_congr_ae (Filter.Eventually.of_forall hpR)
  have hI0 : (∫ x, P x * (f x : ℂ) ∂μ).im = 0 := by
    let g := fun x : ℝ => -Real.sin (cellFrequency d k*x)*f x
    change Complex.imCLM (∫ x, P x * (f x : ℂ) ∂μ) = 0
    rw [← Complex.imCLM.integral_comp_comm hI]
    simp_rw [show ∀ x, Complex.imCLM (P x * (f x : ℂ)) = g x from hpI]
    have hg (x : ℝ) : g (-x) = -g x := by
      unfold g
      rw [mul_neg, Real.sin_neg, he]
      ring
    have hpre : (fun x : ℝ => -x) ⁻¹' Ioo (-d) d = Ioo (-d) d := by
      ext x
      change (-d < -x ∧ -x < d) ↔ (-d < x ∧ x < d)
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding g (Ioo (-d) d)
    rw [hpre] at h
    simp_rw [hg, integral_neg] at h
    change ∫ x, g x ∂μ = 0
    linarith
  rw [periodCoeff_eq_integral hd, ← Complex.ofReal_inv]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change (2*d)⁻¹*(∫ x, P x * (f x : ℂ) ∂μ).re = _
    rw [hR]
    rfl
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    change (2*d)⁻¹*(∫ x, P x * (f x : ℂ) ∂μ).im = 0
    rw [hI0,mul_zero]

private theorem center_cont (p : WaveData) : Continuous (interiorCenter p) := by
  unfold interiorCenter cosineTable
  fun_prop

private theorem center_even (p : WaveData) : Function.Even (interiorCenter p) := by
  intro x
  simp [interiorCenter,cosineTable,Real.cos_neg,mul_neg]

theorem cosineCoeff_sq_center (p : WaveData) (hd : 0 < (p.halfWidth : ℝ)) (i : ℕ) :
    cosineCoeff p.halfWidth (fun x => (interiorCenter p x)^2) i =
      squareRow p i := by
  let d : ℝ := p.halfWidth
  let W : Fin (p.order+1) → ℝ := fun j => (p.projected j : ℝ)
  let A : Fin (p.order+1) → ℝ := fun j => (if j.val=0 then 1 else 2)*W j
  let f := interiorCenter p
  have h (x : ℝ) : cellCos d i x*f x^2 =
      ∑ j, A j * (cellCos d i x*(cellCos d j.val x*f x)) := by
    rw [pow_two, show f x = ∑ j, A j * cellCos d j.val x from rfl]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hI (j : Fin (p.order+1)) : IntegrableOn
      (fun x => A j*(cellCos d i x*(cellCos d j.val x*f x))) (Ioo (-d) d) :=
    (show Continuous (fun x => A j*(cellCos d i x*(cellCos d j.val x*f x))) by
      unfold cellCos
      have hc : Continuous f := center_cont p
      fun_prop).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  unfold cosineCoeff
  change (2*d)⁻¹*(∫ x in Ioo (-d) d, cellCos d i x*f x^2) = _
  simp_rw [h]
  rw [integral_finsetSum Finset.univ (fun j _ => hI j)]
  rw [Finset.mul_sum]
  unfold squareRow
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul]
  have h' : (2*d)⁻¹ * (A j*(∫ x in Ioo (-d) d, cellCos d i x*(cellCos d j.val x*f x))) =
      A j*cosineCoeff d (fun x => cellCos d j.val x*f x) i := by unfold cosineCoeff; ring
  rw [h']
  change A j * cosineCoeff (p.halfWidth : ℝ)
    (fun x => cellCos p.halfWidth j.val x * cosineTable p.halfWidth W x) i = _
  rw [cosineCoeff_cos_mul hd W i j.val]
  have he : ((i : ℤ)+(j.val:ℤ)).natAbs = i+j.val := by omega
  rw [he]
  have hW : ∀ n, tableEntry W n = storedCenter p n := fun _ => rfl
  simp_rw [hW]
  have hcoe : storedCenter p j.val = W j := by unfold storedCenter W; simp [j.isLt]
  by_cases h0 : j.val=0
  · have hj : j = 0 := Fin.ext h0
    subst j
    change storedCenter p 0 = W 0 at hcoe
    simp only [A,Fin.val_zero, ↓reduceIte, Int.cast_ofNat_Int, Int.sub_zero,
      Int.natAbs_natCast,add_zero,one_mul]
    rw [← hcoe]
    ring
  · have hJ : j ≠ 0 := fun he => h0 (congrArg Fin.val he)
    simp [A,h0,hJ,hcoe]
    ring

theorem center_periodCoeff_readback (p : WaveData) (hd : 0 < (p.halfWidth : ℝ)) (k : ℤ) :
    periodCoeff hd (fun x => (interiorCenter p x : ℂ)) k = (storedCenter p k.natAbs : ℂ) := by
  rw [periodCoeff_even_real hd (center_cont p) (center_even p), interiorCenter, cosineCoeff_table hd]
  rfl

theorem square_periodCoeff_readback (p : WaveData) (hd : 0 < (p.halfWidth : ℝ)) (k : ℤ) :
    periodCoeff hd (fun x => ((interiorCenter p x)^2 : ℂ)) k = (squareRow p k.natAbs : ℂ) := by
  simp_rw [← Complex.ofReal_pow]
  have hf : Continuous (fun x => (interiorCenter p x)^2) := (center_cont p).pow 2
  rw [periodCoeff_even_real hd hf (fun x => by rw [center_even p x])]
  have hh : cosineCoeff (p.halfWidth : ℝ) (fun x => (interiorCenter p x)^2) k =
      cosineCoeff (p.halfWidth : ℝ) (fun x => (interiorCenter p x)^2) (k.natAbs : ℤ) := by
    unfold cosineCoeff
    conv_lhs => rw [show (fun x => cellCos (p.halfWidth : ℝ) k x * (interiorCenter p x)^2) = _ from
      funext (fun x => by rw [cellCos_natAbs (p.halfWidth : ℝ) k x])]
  rw [hh,cosineCoeff_sq_center p hd]

theorem finiteResidual_zero_beyond (p : WaveData) {i : ℕ} (hi : 2*p.order < i) :
    finiteResidual p i = 0 := by
  have hzero {k : ℕ} (hk : p.order < k) : storedCenter p k = 0 := by
    unfold storedCenter
    rw [dite_eq_right (by omega)]
  unfold finiteResidual linearRow squareRow
  rw [hzero (by omega : p.order < i),mul_zero,zero_add]
  have h : (∑ j : Fin (p.order+1), storedCenter p j.val *
      (storedCenter p (Int.natAbs ((i : ℤ)-j.val)) +
        if j.val=0 then 0 else storedCenter p (i+j.val))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hj:=j.isLt
    have hi' : j.val ≤ i := by omega
    have hc : (((i : ℤ)-(j.val : ℤ)).natAbs) = i-j.val := by
      rw [← Int.ofNat_sub hi',Int.natAbs_natCast]
    have hj' := Nat.sub_add_cancel hi'
    rw [hc,hzero (by omega : p.order < i-j.val),hzero (by omega : p.order < i+j.val)]
    simp
  rw [h,mul_zero]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
