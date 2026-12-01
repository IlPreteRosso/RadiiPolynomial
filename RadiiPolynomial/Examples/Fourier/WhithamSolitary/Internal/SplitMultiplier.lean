import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CellSeries
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative

/-- Terms indexed by the power of the center frequency r. -/
inductive Power | zero | one | two deriving DecidableEq
def moment : Power → ℤ → ℂ | .zero,_ => 1 | .one,r => (r:ℂ) | .two,r => (r:ℂ)^2

def factor (k : Power) (a : ℝ) (e : ℤ → ℝ) (j : ℤ) : ℝ := match k with
  | .zero => 1/e j
  | .one => 2*a*(j:ℝ)/(e j*lambdaAt a j)
  | .two => a/(e j*lambdaAt a j)

theorem ratio_split (a : ℝ) (ha : 0≤a) (e : ℤ → ℝ) (r j : ℤ) :
    ratioAt a e r j = factor .zero a e j + (r:ℝ)*factor .one a e j + (r:ℝ)^2*factor .two a e j := by
  have hp : 0<lambdaAt a j := by unfold lambdaAt;positivity
  by_cases he:e j=0
  · simp [factor,ratioAt,he]
  · unfold ratioAt factor
    field_simp [he,hp.ne']
    unfold lambdaAt;push_cast;ring

private theorem degree_abs (j : ℤ) (hj : j≠0) : 1≤|(j:ℝ)| := by
  have h : 1≤j.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hj)
  have hc : (j.natAbs:ℝ)=|(j:ℝ)| := by
    cases j with
    | ofNat n => simp
    | negSucc n => simp [Int.natAbs];rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) n])];ring
  rw [←hc];exact_mod_cast h

def factorCap (a L : ℝ) : Power → ℝ | .zero => L | .one => 2*L | .two => a*L

private theorem factorCap_nonneg (a L : ℝ) (ha : 0≤a) (hL : 0≤L) (k : Power) :
    0≤factorCap a L k := by cases k <;> simp [factorCap] <;> positivity

theorem factor_bound (a : ℝ) (ha : 0≤a) (e : ℤ → ℝ) {L : ℝ} (hL : 0≤L)
    (h : ∀ j, |1/e j| ≤ L) (k : Power) (j : ℤ) : |factor k a e j|≤factorCap a L k := by
  have hp : 1 ≤ lambdaAt a j := by unfold lambdaAt; nlinarith [mul_nonneg ha (sq_nonneg (j:ℝ))]
  have hpos : 0<lambdaAt a j := by linarith
  cases k with
  | zero => exact h j
  | two =>
    rw [factor,show a/(e j*lambdaAt a j)=a*(1/e j)/lambdaAt a j by ring,abs_div,abs_mul,
      abs_of_nonneg ha,abs_of_pos hpos]
    apply (div_le_self (mul_nonneg ha (abs_nonneg _)) hp).trans
    exact mul_le_mul_of_nonneg_left (h j) ha
  | one =>
    have hratio : a*|(j:ℝ)| / lambdaAt a j≤1 := by
      rw [div_le_one hpos]
      by_cases hj:j=0
      · simp [hj,lambdaAt]
      · have hsq : |(j:ℝ)| ≤ (j:ℝ)^2 := by nlinarith [mul_nonneg (abs_nonneg (j:ℝ)) (sub_nonneg.mpr (degree_abs j hj)),sq_abs (j:ℝ)]
        unfold lambdaAt
        linarith [mul_le_mul_of_nonneg_left hsq ha]
    rw [factor,show 2*a*(j:ℝ)/(e j*lambdaAt a j)=(2*(1/e j))*(a*(j:ℝ)/lambdaAt a j) by ring,
      abs_mul,abs_mul (2:ℝ) (1/e j),abs_div (a*(j:ℝ)) (lambdaAt a j),abs_mul a (j:ℝ),abs_of_nonneg ha,abs_of_pos hpos,abs_of_pos (by norm_num : (0:ℝ)<2)]
    simpa [factorCap] using mul_le_mul (mul_le_mul_of_nonneg_left (h j) (by norm_num : (0:ℝ)≤2)) hratio
      (div_nonneg (mul_nonneg ha (abs_nonneg _)) hpos.le) (mul_nonneg (by norm_num) hL)

def factorOp (a : ℝ) (ha : 0≤a) (e : ℤ → ℝ) (L : ℝ) (hL : 0≤L)
    (h : ∀ j, |1/e j| ≤ L) (k : Power) : SeriesL2 →L[ℂ] SeriesL2 :=
  diagonalOperator (fun j => (factor k a e j:ℂ)) _ (factorCap_nonneg _ _ ha hL k)
    (fun j => by simpa using factor_bound a ha e hL h k j)

def splitTerm (s : Finset ℤ) (c : ℤ → ℂ) (a : ℝ) (ha : 0≤a) (e : ℤ → ℝ)
    (L : ℝ) (hL : 0≤L) (h : ∀ j, |1/e j|≤L) (k : Power) : SeriesL2 →L[ℂ] SeriesL2 :=
  (multSeries s (fun r => moment k r*c r)).comp (factorOp a ha e L hL h k)

theorem split_derivative (s : Finset ℤ) (c : ℤ → ℂ) (a : ℝ) (ha : 0≤a) (e : ℤ → ℝ)
    (L : ℝ) (hL : 0≤L) (h : ∀ j, |1/e j|≤L) :
    seriesDerivative s c a ha e L hL h = ContinuousLinearMap.id ℂ _ +
      (2:ℂ) • (splitTerm s c a ha e L hL h .zero + splitTerm s c a ha e L hL h .one +
        splitTerm s c a ha e L hL h .two) := by
  ext x i
  rw [seriesDerivative_coeff]
  simp only [add_apply,smul_apply,ContinuousLinearMap.id_apply,splitTerm,ContinuousLinearMap.comp_apply,
    lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,multSeries_coeff,
    factorOp,diagonalOperator_coeff,moment,one_mul]
  congr 1
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro r _
  rw [ratio_split _ ha]
  push_cast;ring

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
