import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PairedEntries

noncomputable section
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary
open scoped BigOperators

def extendedMoment (w : WaveCase) (power : ℕ) (i : Fin (w.data.order+1)) (j : ℕ) : ℚ :=
  ∑ k, caseMatrix w i k * (k.val:ℚ)^power*rationalEntry w.data k.val j

def pqValue (w : WaveCase) (i : Fin (w.data.order+1)) (j : ℕ) : ℝ :=
  -2*((extendedMoment w 0 i j:ℝ)+alpha (caseModel w) w.data*(extendedMoment w 2 i j:ℝ))/
    cellLinearSymbol (caseModel w) w.data.halfWidth j

private theorem two_modes (p : WaveData) (k j : ℕ) :
    2*(centerCoeff p ((k:ℤ)-(j:ℤ))+(if j=0 then 0 else centerCoeff p ((k:ℤ)+j))) =
      2*(rationalEntry p k j:ℂ) := by
  have hw:=congrArg (fun a : ℝ => (a:ℂ)) (center_row p k j)
  unfold centerMulRow at hw
  by_cases h:j=0 <;> simp [h,centerCoeff,show ((k:ℤ)+j).natAbs=k+j by omega] at hw ⊢ <;> exact hw

theorem pq_paired_entry (w : WaveCase) (i : Fin (w.data.order+1)) (j : ℕ) (hj : w.data.order<j) :
    waveDefect w (pairedMode j) i.val=(pqValue w i j:ℂ) := by
  change pairedMode j (i.val:ℤ) - seriesB (caseMatrix w) (fun i => (wCaseFn w i:ℝ)) (D w (pairedMode j)) i.val=_
  simp only [seriesB_coeff,pairedMode_coeff,Int.natAbs_natCast,dite_eq_left (show i.val≤w.data.order by omega),ite_eq_right (by omega : ¬ i.val=j)]
  let a:=alpha (caseModel w) w.data
  let s:=cellLinearSymbol (caseModel w) w.data.halfWidth j
  have hd (k : Fin (w.data.order+1)) : D w (pairedMode j) (k.val:ℤ) =
      2*(rationalEntry w.data k.val j:ℂ)*((1+a*(k.val:ℝ)^2)/s:ℝ) := by
    rw [D_paired_coeff,Int.natAbs_natCast,ite_eq_right (by omega : ¬k.val=j),zero_add,two_modes]
    rfl
  simp_rw [hd]
  have row (k : Fin (w.data.order+1)) :
      (caseMatrix w i k:ℂ)*(2*(rationalEntry w.data k.val j:ℂ)*((1+a*(k.val:ℝ)^2)/s:ℝ)) =
      (2:ℂ)/(s:ℂ)*(((caseMatrix w i k:ℂ)*(rationalEntry w.data k.val j:ℂ))+
      (a:ℂ)*((caseMatrix w i k:ℂ)*(k.val:ℂ)^2*(rationalEntry w.data k.val j:ℂ))) := by push_cast;ring
  simp_rw [row]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
  unfold pqValue extendedMoment
  push_cast; simp only [pow_zero,mul_one,zero_sub]
  dsimp only [s,a];ring

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
