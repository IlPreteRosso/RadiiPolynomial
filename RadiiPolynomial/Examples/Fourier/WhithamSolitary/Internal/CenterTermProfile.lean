import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.DerivativeMomentData
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.MomentIntegral
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.WeightedError

noncomputable section
open MeasureTheory Set Complex
open scoped Interval

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

def cellTrig (k : CenterTerm) (d : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  if k = .first then Real.sin (cellFrequency d i*x) else cellCos d i x

def actualTermProfile (k : CenterTerm) (p : WaveData) (x : ℝ) : ℝ :=
  ∑ i : Fin (p.order+1), termAmplitude k p i*cellTrig k p.halfWidth i.val x

theorem actualTermProfile_continuous (k : CenterTerm) (p : WaveData) :
    Continuous (actualTermProfile k p) := by
  unfold actualTermProfile
  by_cases hk : k=.first <;> simp only [cellTrig, hk, cellCos,↓reduceIte] <;> fun_prop

theorem actualTermProfile_norm_even (k : CenterTerm) (p : WaveData) :
    Function.Even (fun x => ‖(actualTermProfile k p x : ℂ)‖) := by
  intro x
  simp only [Complex.norm_real,Real.norm_eq_abs]
  by_cases hk : k = .first
  · have hs : actualTermProfile k p (-x) = -actualTermProfile k p x := by
      simp only [actualTermProfile,cellTrig,hk,↓reduceIte,mul_neg,Real.sin_neg,Finset.sum_neg_distrib]
    rw [hs,abs_neg]
  · refine congrArg abs ?_
    simp [actualTermProfile,cellTrig,hk,cellCos,Real.cos_neg,mul_neg]

theorem actualTermProfile_norm_le (k : CenterTerm) (p : WaveData) (x : ℝ) :
    ‖(actualTermProfile k p x : ℂ)‖ ≤ (termAmplitudeMass k p : ℝ) := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans (termAmplitude_mass_le k p))
  intro i _
  rw [abs_mul]
  calc
    _ ≤ |termAmplitude k p i| * 1 := mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    _ = _ := mul_one _

  unfold cellTrig cellCos
  split_ifs
  · exact Real.abs_sin_le_one _
  · exact Real.abs_cos_le_one _

private theorem cellTrig_mul (k : CenterTerm) (d : ℝ) (i j : ℕ) (x : ℝ) :
    cellTrig k d i x*cellTrig k d j x =
      (cellCos d (((i:ℤ)-(j:ℤ)).natAbs : ℤ) x +
        (paritySign k:ℝ)*cellCos d ((i+j:ℕ):ℤ) x)/2 := by
  rw [← cellCos_natAbs d ((i:ℤ)-(j:ℤ)) x]
  have hcast : ((i+j : ℕ):ℤ) = (i:ℤ)+(j:ℤ) := by exact_mod_cast rfl
  rw [hcast]
  cases k
  · simp [cellTrig, paritySign]
    rw [cellCos_product]
    ring
  · simp only [cellTrig,paritySign,↓reduceIte,Rat.cast_neg,Rat.cast_one,neg_mul]
    have hs : cellFrequency d ((i:ℤ)+(j:ℤ))*x = cellFrequency d (i:ℤ)*x+cellFrequency d (j:ℤ)*x := by
      simp [cellFrequency,add_mul,add_div]
    have ht : cellFrequency d ((i:ℤ)-(j:ℤ))*x = cellFrequency d (i:ℤ)*x-cellFrequency d (j:ℤ)*x := by
      simp [cellFrequency,sub_mul,sub_div]
    simp only [cellCos,hs,ht,Real.cos_add,Real.cos_sub]
    ring
  · simp [cellTrig, paritySign]
    rw [cellCos_product]
    ring

theorem termMoment_exact (k : CenterTerm) (p : WaveData) (hd : 0 < p.halfWidth)
    (a : ℚ) (ha : 0 < a) :
    exponentialMoment (a:ℝ) p.halfWidth (fun x => (actualTermProfile k p x : ℂ)) =
      (1-Real.exp (-4*(a : ℝ)*p.halfWidth))*signedTermMoment k p a := by
  let d : ℝ := p.halfWidth
  let b : ℝ := 2*(a : ℝ)
  let E : ℝ → ℝ := fun x => Real.exp (b*(x-d))
  have hb : 0 < b := mul_pos (by norm_num) (Rat.cast_pos.2 ha)
  have hd' : 0 < d := Nat.cast_pos.2 hd
  let term := fun (i j : Fin (p.order+1)) (t : ℝ) =>
    E t*((termAmplitude k p i * cellTrig k d i.val t)*(termAmplitude k p j * cellTrig k d j.val t))
  have hFun (x : ℝ) : E x*(actualTermProfile k p x)^2 = ∑ i, ∑ j, term i j x := by
    unfold actualTermProfile term
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  have htc (i j : Fin (p.order+1)) : Continuous (term i j) := by
    unfold term E
    by_cases hk : k=.first <;> simp only [cellTrig,hk,cellCos,↓reduceIte] <;> fun_prop
  have hIntegrable (i j : Fin (p.order+1)) :
      IntegrableOn (term i j) (Ioo (-d) d) :=
    (htc i j).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hTerm (i j : Fin (p.order+1)) :
      (∫ x in Ioo (-d) d, term i j x) =
        (1-Real.exp (-2*b*d)) *
          (termAmplitude k p i*termAmplitude k p j *
            ((momentWeight p a (((i.val : ℤ)-(j.val : ℤ)).natAbs)+
              (paritySign k:ℝ)*momentWeight p a (i.val+j.val))/2)) := by
    let u : ℕ := i.val+j.val
    let v : ℕ := ((i.val : ℤ)-(j.val : ℤ)).natAbs
    have h' (x : ℝ) : term i j x =
        (termAmplitude k p i*termAmplitude k p j)*
        (E x*cellCos d v x + (paritySign k:ℝ)*(E x*cellCos d u x))/2 := by
      unfold term
      rw [show (termAmplitude k p i * cellTrig k d i.val x)*(termAmplitude k p j * cellTrig k d j.val x) =
        (termAmplitude k p i*termAmplitude k p j)*(cellTrig k d i.val x*cellTrig k d j.val x) by ring,
        cellTrig_mul]
      change E x*(termAmplitude k p i*termAmplitude k p j*
        ((cellCos d v x+(paritySign k:ℝ)*cellCos d u x)/2)) = _
      ring
    have hI (n : ℕ) : IntegrableOn (fun x => E x*cellCos d n x) (Ioo (-d) d) :=
      (show Continuous (fun x => E x*cellCos d n x) by unfold E cellCos; fun_prop).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    simp_rw [h',integral_div,integral_const_mul,integral_add (hI v) ((hI u).const_mul _),
      integral_const_mul]
    have hEval (n : ℕ) : (∫ x in Ioo (-d) d, E x*cellCos d n x) =
        (1-Real.exp (-2*b*d))*momentWeight p a n :=
      integral_exponential_cosine hd' hb n
    rw [hEval u,hEval v]
    change _ = _ * (termAmplitude k p i * termAmplitude k p j *
      ((momentWeight p a v+(paritySign k:ℝ)*momentWeight p a u)/2))
    ring
  unfold exponentialMoment
  simp_rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  change (∫ x in Ioo (-d) d, E x*(actualTermProfile k p x)^2) = _
  simp_rw [hFun]
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hIntegrable i j))]
  simp_rw [integral_finsetSum Finset.univ (fun j _ => hIntegrable _ j),hTerm]
  unfold signedTermMoment
  simp_rw [Finset.mul_sum]
  rw [show -2*b*d = -4*(a : ℝ)*p.halfWidth by dsimp [b,d]; ring]

theorem termMoment_le (k : CenterTerm) (p : WaveData) (hd : 0 < p.halfWidth)
    (a : ℚ) (ha : 0 < a) {M : ℝ} (hM : 0 ≤ M) (h : signedTermMoment k p a ≤ M) :
    exponentialMoment (a:ℝ) p.halfWidth (fun x => (actualTermProfile k p x : ℂ)) ≤ M := by
  rw [termMoment_exact k p hd a ha]
  have hpos : 0 ≤ 1-Real.exp (-4*(a : ℝ)*p.halfWidth) := by
    apply sub_nonneg.2
    apply Real.exp_le_one_iff.2
    have hp : 0 ≤ (a : ℝ) := (Rat.cast_pos.2 ha).le
    nlinarith [mul_nonneg hp (show 0 ≤ (p.halfWidth : ℝ) by positivity)]
  exact (mul_le_mul_of_nonneg_left h hpos).trans (by
    linarith [mul_nonneg hM (Real.exp_nonneg (-4*(a : ℝ)*p.halfWidth))])

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
