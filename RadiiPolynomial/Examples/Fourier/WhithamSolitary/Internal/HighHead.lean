import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PairedEntries
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.HeadHilbert
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.TailRaw

noncomputable section
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell Complex ContinuousLinearMap
open scoped BigOperators ComplexConjugate

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

theorem qp_bound_of_entries (w : WaveCase)
    (hEntry : ∀ j : Fin (w.data.order+1), ∀ i : ℕ, w.data.order < i →
      waveDefect w (pairedMode j.val) (i:ℤ) = -(boundaryValue w i j.val:ℂ))
    (x : SeriesL2) (he : SeriesEven x) (hr : SeriesReal x) :
    ‖highCut w.data.order (waveDefect w (lowCut w.data.order x))‖ ≤
      (qpCap w : ℝ)*‖lowCut w.data.order x‖ := by
  let N := w.data.order
  let T := (highCut N).comp (waveDefect w)
  let u := lowCut N x
  let y := T u
  let a := fun j : Fin (N+1) => x (j.val:ℤ)
  have hu := realEven_bridge (low_even he : SeriesEven u) (low_real hr : SeriesReal u)
  have hD : IsRealEvenSeries (D w u) := cellDerivative_realEven _ _ _ _ _ hu
  have hBD : IsRealEvenSeries (B w (D w u)) := seriesB_realEven _ _ _ hD
  have hE : SeriesEven (waveDefect w u) := (hu.sub hBD).1
  have hre : SeriesEven y := high_even hE
  have hy : y = ∑ j : Fin (N+1), a j • T (pairedMode j.val) := by
    unfold y u
    rw [head_paired _ _ he,map_sum]
    simp only [map_smul,a]
  have hylow (k : ℤ) (hk : k.natAbs ≤ N) : y k=0 := by
    change highCut N (waveDefect w u) k=0
    rw [highCut_coeff,ite_eq_right (not_lt_of_ge hk)]
  have hyhigh (k : ℤ) (hk : N+2*N < k.natAbs) : y k=0 := by
    rw [hy,sum_read]
    apply Finset.sum_eq_zero
    intro j _
    change a j * highCut N (waveDefect w (pairedMode j.val)) k=0
    rw [highCut_coeff,ite_eq_left (by omega),
      defect_paired_off_thrice w (Nat.le_of_lt_succ j.isLt) k (by omega),mul_zero]
  have hY : ‖y‖^2 = ∑ i : Fin (2*N), 2*‖y ((N+1+i.val:ℕ):ℤ)‖^2 :=
    norm_sq_high_supported hre hylow hyhigh
  have hRow (i : Fin (2*N)) : y ((N+1+i.val:ℕ):ℤ) =
      ∑ j : Fin (N+1), a j * (-(boundaryValue w (N+1+i.val) j.val:ℂ)) := by
    rw [hy,sum_read]
    apply Finset.sum_congr rfl
    intro j _
    change a j * highCut N (waveDefect w (pairedMode j.val)) ((N+1+i.val:ℕ):ℤ)=_
    rw [highCut_coeff,ite_eq_left (by rw [Int.natAbs_natCast]; omega),
      hEntry j (N+1+i.val) (by omega)]
  have hUSq : ‖u‖^2 = ∑ j : Fin (N+1), positiveMass j.val*‖a j‖^2 :=
    head_sq he N
  let r := fun (i : Fin (2*N)) (j : Fin (N+1)) =>
    (boundaryColumnWeight j.val:ℝ)*(boundaryValue w (N+1+i.val) j.val)^2
  have hMass : (∑ i : Fin (2*N), ∑ j : Fin (N+1), r i j) = qpFiniteMassSq w := by
    rw [Finset.sum_comm]
    simp only [qpFiniteMassSq,Finset.mul_sum,r,N]
  have hRowBound (i : Fin (2*N)) :
      2*‖y ((N+1+i.val:ℕ):ℤ)‖^2 ≤ (∑ j : Fin (N+1), r i j)*‖u‖^2 := by
    rw [hRow i,hUSq]
    simpa only [Complex.ofReal_neg,neg_sq,r] using
      folded_row_sq a (fun j => -(boundaryValue w (N+1+i.val) j.val))
  have hCap : 0 ≤ (qpCap w:ℝ) := by cases w <;> norm_num [qpCap]
  change ‖y‖ ≤ (qpCap w:ℝ)*‖u‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCap (norm_nonneg _))).1
  rw [mul_pow, hY]
  calc
    _ ≤ ∑ i : Fin (2*N), (∑ j : Fin (N+1), r i j)*‖u‖^2 :=
      Finset.sum_le_sum fun i _ => hRowBound i
    _ = qpFiniteMassSq w*‖u‖^2 := by rw [← Finset.sum_mul,hMass]
    _ ≤ _ := mul_le_mul_of_nonneg_right (qpFiniteMassSq_bound w) (sq_nonneg _)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
