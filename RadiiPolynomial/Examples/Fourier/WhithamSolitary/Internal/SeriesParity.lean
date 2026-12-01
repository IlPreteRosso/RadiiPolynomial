import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CellDefectTransport
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SeriesPreconditioner

noncomputable section
open Complex Set
open scoped ComplexConjugate

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

private theorem sum_neg_band (N : ℕ) (f : ℤ→ℂ) :
    (∑ r∈Finset.Icc (-(N:ℤ)) (N:ℤ), f (-r)) =
      ∑ r∈Finset.Icc (-(N:ℤ)) (N:ℤ), f r := by
  apply Finset.sum_bij (fun r _ => -r)
  · intro r hr
    simp only [Finset.mem_Icc] at hr ⊢
    omega
  · intro a ha b hb h
    omega
  · intro b hb
    refine ⟨-b,?_,by simp⟩
    simp only [Finset.mem_Icc] at hb ⊢
    omega
  · intro a ha
    rfl

private theorem cellFreq_neg (d : ℝ) (k : ℤ) :
    cellFrequency d (-k) = -cellFrequency d k := by
  simp [cellFrequency,neg_div]

private theorem cellEll_neg (m : GraphModel) (p : WaveData) (k : ℤ) :
    cellEll m p (-k)=cellEll m p k := by
  simp [cellEll,cellFreq_neg,whithamSymbol_neg]

private theorem cellLambda_neg (m : GraphModel) (p : WaveData) (k : ℤ) :
    lambdaAt (alpha m p) (-k)=lambdaAt (alpha m p) k := by
  rw [lambda_signed,lambda_signed,cellFreq_neg,neg_sq]

theorem cellDerivative_realEven (m : GraphModel) (p : WaveData) (hν : 0≤m.lift)
    (hgap : HasSymbolGap m) (x : SeriesL2) (hx : IsRealEvenSeries x) :
    IsRealEvenSeries (cellDerivative m p hν hgap x) := by
  constructor
  · intro i
    rw [cellDerivative_coeff,cellDerivative_coeff,hx.1]
    congr 1
    unfold band
    conv_rhs => rw [← sum_neg_band]
    apply Finset.sum_congr rfl
    intro r _
    simp only [show -i-r= -(i+r) by omega,
      show i- -r=i+r by omega, WaveTerms.centerCoeff_neg,
      cellEll_neg,cellLambda_neg,hx.1]
  · intro i
    rw [cellDerivative_coeff,map_add,map_sum,hx.2]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    simp [map_mul,map_ofNat,centerCoeff,hx.2]

theorem WaveTerms.derivativeSeries_realEven {m : GraphModel} {p : WaveData} {a s : ℝ}
    (P : WaveTerms m p a s) (x : SeriesL2) (hx : IsRealEvenSeries x) :
    IsRealEvenSeries (P.derivativeSeries x) :=
  cellDerivative_realEven m p (by linarith [P.lift_lower]) P.symbol_gap x hx

theorem seriesB_realEven {N : ℕ} (U : Matrix (Fin (N+1)) (Fin (N+1)) ℚ)
    (W : Fin (N+1)→ℝ) (x : SeriesL2) (hx : IsRealEvenSeries x) :
    IsRealEvenSeries (seriesB U W x) := by
  constructor
  · intro i
    rw [seriesB_coeff,seriesB_coeff]
    simp only [Int.natAbs_neg]
    by_cases h : i.natAbs ≤ N
    · simp [h]
    · rw [dite_eq_right h,dite_eq_right h]
      conv_rhs => rw [← sum_neg_band]
      apply Finset.sum_congr rfl
      intro r _
      simp only [show -i-r= -(i+r) by omega,
        show i- -r=i+r by omega,signedWeight,Int.natAbs_neg,hx.1]
  · intro i
    rw [seriesB_coeff]
    by_cases h : i.natAbs ≤ N
    · rw [dite_eq_left h,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp [map_mul,hx.2]
    · rw [dite_eq_right h,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul,hx.2]
      unfold signedWeight
      split_ifs <;> simp

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
