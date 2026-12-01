import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ActualOps
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.FiniteModel
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.FiniteBounds

noncomputable section
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

theorem centerCoeff_off_band (p : WaveData) (r : ℤ) (hr : r ∉ band p) :
    centerCoeff p r = 0 := by
  simp only [band,Finset.mem_Icc] at hr
  have hh : ¬r.natAbs < p.order+1 := by omega
  simp [centerCoeff,storedCenter,hh]

private theorem sum_single_supported (s : Finset ℤ) (f : ℤ→ℂ)
    (hf : ∀ r ∉ s, f r = 0) (k : ℤ) :
    ∑ r ∈ s, (if r=k then f r else 0) = f k := by
  classical
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (hf k h).symm

private theorem sum_paired_supported (s : Finset ℤ) (f : ℤ→ℂ)
    (hf : ∀ r ∉ s, f r=0) (i : ℤ) (j : ℕ) :
    (∑ r ∈ s, (if (i-r).natAbs=j then f r else 0)) =
      f (i-(j:ℤ))+(if j=0 then 0 else f (i+(j:ℤ))) := by
  classical
  have h (r : ℤ) : (if (i-r).natAbs=j then f r else 0) =
      (if r=i-(j:ℤ) then f r else 0) +
        (if j≠0 ∧ r=i+(j:ℤ) then f r else 0) := by
    split_ifs <;> first | (simp; done) | omega
  simp_rw [h,Finset.sum_add_distrib,sum_single_supported s f hf]
  rw [add_right_inj]
  by_cases h₀ : j=0
  · simp [h₀]
  · simpa only [h₀,ne_eq,not_false_eq_true,true_and,ite_false] using sum_single_supported s f hf (i+(j:ℤ))

theorem lambdaAbs (w : WaveCase) (k : ℤ) :
    lambdaAt (alpha (caseModel w) w.data) k =
      lambdaAt (alpha (caseModel w) w.data) k.natAbs := by
  rw [lambda_signed, lambda_signed]
  cases k with
  | ofNat n => rfl
  | negSucc n =>
    rw [show cellFrequency (w.data.halfWidth:ℝ) (Int.negSucc n) =
      -cellFrequency (w.data.halfWidth:ℝ) (Int.negSucc n).natAbs by
        unfold cellFrequency; simp [Int.natAbs];  ring,neg_sq]

theorem lambdaAt_cellLift (w : WaveCase) (k : ℕ) :
    lambdaAt (alpha (caseModel w) w.data) (k:ℤ) =
      cellLiftSymbol (caseModel w) w.data.halfWidth k := by
  rw [lambda_signed]
  rfl

theorem D_paired_coeff (w : WaveCase) (j : ℕ) (i : ℤ) :
    D w (pairedMode j) i =
      (if i.natAbs=j then 1 else 0) +
        2 * (centerCoeff w.data (i-(j:ℤ))+(if j=0 then 0 else centerCoeff w.data (i+(j:ℤ)))) *
        ((lambdaAt (alpha (caseModel w) w.data) i /
          cellLinearSymbol (caseModel w) w.data.halfWidth j : ℝ):ℂ) := by
  unfold D
  rw [cellDerivative_coeff,pairedMode_coeff]
  congr 1
  let q : ℂ := (lambdaAt (alpha (caseModel w) w.data) i /
      cellLinearSymbol (caseModel w) w.data.halfWidth j : ℝ)
  have hs (r : ℤ) : 2*centerCoeff w.data r*
        ((lambdaAt (alpha (caseModel w) w.data) i /
          (cellEll (caseModel w) w.data (i-r)*
            lambdaAt (alpha (caseModel w) w.data) (i-r)):ℝ):ℂ) *
          pairedMode j (i-r) = (if (i-r).natAbs=j then 2*centerCoeff w.data r*q else 0) := by
    rw [pairedMode_coeff]
    split_ifs with he
    · rw [mul_one,ell_abs w (i-r),lambdaAbs w (i-r),he,lambdaAt_cellLift w j]
      rfl
    · rw [mul_zero]
  simp_rw [hs]
  rw [sum_paired_supported (band w.data) (fun r => 2*centerCoeff w.data r*q) (by
    intro r hr
    rw [centerCoeff_off_band _ _ hr,mul_zero,zero_mul])]
  split_ifs <;> ring

theorem D_paired_off_twice (w : WaveCase) {j : ℕ} (hj : j ≤ w.data.order) (i : ℤ)
    (hi : 2*w.data.order < i.natAbs) : D w (pairedMode j) i=0 := by
  rw [D_paired_coeff,ite_eq_right (by omega)]
  have hL : i-(j:ℤ) ∉ band w.data := by simp only [band,Finset.mem_Icc]; omega
  have hR : i+(j:ℤ) ∉ band w.data := by simp only [band,Finset.mem_Icc]; omega
  simp [centerCoeff_off_band _ _ hL,centerCoeff_off_band _ _ hR]

theorem defect_paired_off_thrice (w : WaveCase) {j : ℕ} (hj : j ≤ w.data.order) (i : ℤ)
    (hi : 3*w.data.order < i.natAbs) : waveDefect w (pairedMode j) i=0 := by
  change pairedMode j i - (seriesB (caseMatrix w) (fun i => (wCaseFn w i:ℝ)) (D w (pairedMode j))) i = 0
  rw [pairedMode_coeff,ite_eq_right (by omega),seriesB_coeff,dite_eq_right (by omega)]
  suffices h : ∑ r∈Finset.Icc (-(w.data.order:ℤ)) w.data.order,
      signedWeight (fun i => (wCaseFn w i:ℝ)) r * D w (pairedMode j) (i-r) = 0 by rw [h,sub_zero]
  apply Finset.sum_eq_zero
  intro r hr
  have hr' := Finset.mem_Icc.1 hr
  rw [D_paired_off_twice w hj _ (by omega),mul_zero]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
