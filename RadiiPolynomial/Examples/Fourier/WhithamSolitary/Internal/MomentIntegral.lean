import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.MomentData
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CellDerivatives

/-! Turn the exact signed computation into a weighted integral of the
actual twice-lifted periodic center. -/

noncomputable section
open MeasureTheory Set
open scoped Interval

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

theorem integral_exponential_cosine {d b : ℝ} (hd : 0 < d) (hb : 0 < b) (n : ℕ) :
    (∫ x in Ioo (-d) d, Real.exp (b*(x-d))*cellCos d n x) =
      (1-Real.exp (-2*b*d))*(((-1 : ℝ)^n)*b/(b^2+(cellFrequency d n)^2)) := by
  let q := cellFrequency d (n : ℤ)
  let exp := fun x : ℝ => Real.exp (b*(x-d))
  let H := fun x : ℝ => exp x * (b*Real.cos (q*x)+q*Real.sin (q*x)) / (b^2+q^2)
  have hden : 0 < b^2+q^2 := by positivity
  have dE (x : ℝ) : HasDerivAt exp (exp x*b) x := by
    unfold exp
    simpa [id_eq] using ((((hasDerivAt_id x).sub_const d).const_mul b).exp)
  have dC (x : ℝ) : HasDerivAt (fun y : ℝ => Real.cos (q*y)) (-Real.sin (q*x)*q) x := by
    simpa using ((hasDerivAt_id x).const_mul q).cos
  have dS (x : ℝ) : HasDerivAt (fun y : ℝ => Real.sin (q*y)) (Real.cos (q*x)*q) x := by
    simpa using ((hasDerivAt_id x).const_mul q).sin
  have hD (x : ℝ) : HasDerivAt H (exp x*cellCos d n x) x := by
    have H' := ((dE x).mul (((dC x).const_mul b).add ((dS x).const_mul q))).div_const (b^2+q^2)
    convert H' using 1
    unfold cellCos q
    simp only [Pi.add_apply]
    field_simp; ring
  have hc : Continuous (fun x => exp x*cellCos d n x) := by unfold exp cellCos; fun_prop
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
    (hc.intervalIntegrable _ _)]
  have he : q*d = (n : ℝ)*Real.pi := by
    unfold q cellFrequency
    push_cast
    exact div_mul_cancel₀ _ hd.ne'
  unfold H exp
  rw [he, mul_neg, he, Real.cos_neg, Real.sin_neg, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
  simp only [sub_self, mul_zero,Real.exp_zero,neg_zero,add_zero,one_mul]
  rw [show b*(-d-d) = -2*b*d by ring]
  change _ = (1-Real.exp (-2*b*d))*(((-1 : ℝ)^n)*b/(b^2+q^2))
  ring

def twiceInterior (p : WaveData) (x : ℝ) : ℝ :=
  ∑ i : Fin (p.order+1), twiceAmplitude p i * cellCos p.halfWidth i.val x

theorem twiceInterior_even (p : WaveData) : Function.Even (twiceInterior p) := by
  intro x
  simp [twiceInterior, cellCos, mul_neg, Real.cos_neg]

theorem weighted_twice_lifted_moment (p : WaveData) (hd : 0 < p.halfWidth)
    (a : ℚ) (ha : 0 < a) :
    (∫ x in Ioo (-(p.halfWidth : ℝ)) p.halfWidth,
      Real.exp (2*(a : ℝ)*(x-p.halfWidth))*(twiceInterior p x)^2) =
      (1-Real.exp (-4*(a : ℝ)*p.halfWidth))*liftedMoment p a := by
  let d : ℝ := p.halfWidth
  let b : ℝ := 2*(a : ℝ)
  let E : ℝ → ℝ := fun x => Real.exp (b*(x-d))
  have hb : 0 < b := mul_pos (by norm_num) (Rat.cast_pos.2 ha)
  have hd' : 0 < d := Nat.cast_pos.2 hd
  let term := fun (i j : Fin (p.order+1)) (t : ℝ) =>
    E t*((twiceAmplitude p i * cellCos d i.val t)*(twiceAmplitude p j * cellCos d j.val t))
  have hFun (x : ℝ) : E x*(twiceInterior p x)^2 = ∑ i, ∑ j, term i j x := by
    unfold twiceInterior term
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hIntegrable (i j : Fin (p.order+1)) :
      IntegrableOn (term i j) (Ioo (-d) d) :=
    (show Continuous (term i j) by unfold term E cellCos; fun_prop).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hTerm (i j : Fin (p.order+1)) :
      (∫ x in Ioo (-d) d, term i j x) =
        (1-Real.exp (-2*b*d)) *
          (twiceAmplitude p i*twiceAmplitude p j *
            ((momentWeight p a (i.val+j.val)+
              momentWeight p a (((i.val : ℤ)-(j.val : ℤ)).natAbs))/2)) := by
    let u : ℕ := i.val+j.val
    let v : ℕ := ((i.val : ℤ)-(j.val : ℤ)).natAbs
    have h' (x : ℝ) : term i j x =
        (twiceAmplitude p i*twiceAmplitude p j)*(E x*cellCos d u x + E x*cellCos d v x)/2 := by
      unfold term
      rw [show (twiceAmplitude p i * cellCos d i.val x)*(twiceAmplitude p j * cellCos d j.val x) =
        (twiceAmplitude p i*twiceAmplitude p j)*(cellCos d i.val x*cellCos d j.val x) by ring,
        cellCos_product]
      rw [cellCos_natAbs d (((i.val : ℤ)-(j.val : ℤ)))]
      change E x * (twiceAmplitude p i*twiceAmplitude p j*((cellCos d u x+cellCos d v x)/2)) = _
      ring
    have hI (n : ℕ) : IntegrableOn (fun x => E x*cellCos d n x) (Ioo (-d) d) :=
      (show Continuous (fun x => E x*cellCos d n x) by unfold E cellCos; fun_prop).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    simp_rw [h', integral_div, integral_const_mul, integral_add (hI u) (hI v)]
    have hEval (n : ℕ) : (∫ x in Ioo (-d) d, E x*cellCos d n x) =
        (1-Real.exp (-2*b*d))*momentWeight p a n :=
      integral_exponential_cosine hd' hb n
    rw [hEval u,hEval v]
    change _ = _ * (twiceAmplitude p i * twiceAmplitude p j * ((momentWeight p a u+momentWeight p a v)/2))
    ring
  change (∫ x in Ioo (-d) d, E x*(twiceInterior p x)^2) = _
  simp_rw [hFun]
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hIntegrable i j))]
  simp_rw [integral_finsetSum Finset.univ (fun j _ => hIntegrable _ j), hTerm]
  unfold liftedMoment
  simp_rw [Finset.mul_sum]
  rw [show -2*b*d = -4*(a : ℝ)*p.halfWidth by dsimp [b,d]; ring]

theorem weighted_twice_moment_le (p : WaveData) (hd : 0 < p.halfWidth)
    (a : ℚ) (ha : 0 < a) {Q : ℝ} (hQ : 0 ≤ Q) (h : liftedMoment p a ≤ Q) :
    (∫ x in Ioo (-(p.halfWidth : ℝ)) p.halfWidth,
      Real.exp (2*(a : ℝ)*(x-p.halfWidth))*(twiceInterior p x)^2) ≤ Q := by
  rw [weighted_twice_lifted_moment p hd a ha]
  have hpos : 0 ≤ 1-Real.exp (-4*(a : ℝ)*p.halfWidth) := by
    apply sub_nonneg.2
    apply Real.exp_le_one_iff.2
    have h₁ : 0 ≤ (a : ℝ) := (Rat.cast_pos.2 ha).le
    nlinarith [mul_nonneg h₁ (show 0 ≤ (p.halfWidth : ℝ) by positivity)]
  calc
    _ ≤ (1-Real.exp (-4*(a : ℝ)*p.halfWidth))*Q := mul_le_mul_of_nonneg_left h hpos
    _ ≤ Q := by linarith [mul_nonneg hQ (Real.exp_nonneg (-4*(a : ℝ)*p.halfWidth))]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
