import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SplitMultiplier
noncomputable section
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

def High (N : ℕ) (x : SeriesL2) : Prop := ∀ j : ℤ, j.natAbs≤N → x j=0

theorem diagonal_on_high {N : ℕ} {x : SeriesL2} (hx : High N x) (f : ℤ → ℂ)
    (C : ℝ) (hC : 0≤C) (g : ∀ i, ‖f i‖≤C)
    (B : ℝ) (hB : 0≤B) (b : ∀ i : ℤ, N < i.natAbs → ‖f i‖≤B) :
    ‖diagonalOperator f C hC g x‖ ≤ B*‖x‖ := by
  let h : ℤ → ℂ := fun j => if N<j.natAbs then f j else 0
  have hh (j : ℤ) : ‖h j‖≤B := by
    by_cases hj : N<j.natAbs
    · simpa only [h,ite_eq_left hj] using b j hj
    · simp [h,hj,hB]
  have he : diagonalOperator f C hC g x=diagonalLp h B hB hh x := by
    ext j
    change f j*x j = h j*x j
    by_cases hj : N<j.natAbs
    · simp [h,hj]
    · simp [h,hj,hx j (by omega : j.natAbs≤N)]
  rw [he];exact diagonalLp_norm_le _ _ _ _ x

private theorem abs_index (j : ℤ) : (j.natAbs:ℝ)=|(j:ℝ)| := by
  cases j with
  | ofNat i => simp
  | negSucc i => simp [Int.natAbs];rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) i])];ring

def highCap (L : ℝ) (N : ℕ) : Power → ℝ
  | .zero => L | .one => 2*L/((N:ℝ)+1) | .two => L/((N:ℝ)+1)^2

theorem high_factor_bound (a : ℝ) (ha : 0≤a) (e : ℤ → ℝ) (N : ℕ) (j : ℤ) (hj : N<j.natAbs)
    (L : ℝ) (hL : 0≤L) (he : |1/e j|≤L) (k : Power) : |factor k a e j|≤highCap L N k := by
  let n : ℝ := N+1
  have hn : 0<n := by dsimp [n];positivity
  have hk : n≤|(j:ℝ)| := by
    rw [←abs_index j];change (N:ℝ)+1≤j.natAbs;exact_mod_cast hj
  have hp : 0<lambdaAt a j := by unfold lambdaAt;positivity
  have hu : |(j:ℝ)| *n ≤ (j:ℝ)^2 := by
    have h := mul_le_mul_of_nonneg_left hk (abs_nonneg (j:ℝ))
    nlinarith only [h,sq_abs (j:ℝ)]
  have hv : n^2 ≤ (j:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hn.le hk 2
  have h1 : a*|(j:ℝ)|/lambdaAt a j≤1/n := by
    apply (div_le_div_iff₀ hp hn).mpr
    unfold lambdaAt;linarith only [mul_le_mul_of_nonneg_left hu ha,show a*|(j:ℝ)| *n=a*(|(j:ℝ)| *n) by ring]
  have h2 : a/lambdaAt a j≤1/n^2 := by
    apply (div_le_div_iff₀ hp (sq_pos_of_pos hn)).mpr
    unfold lambdaAt;linarith only [mul_le_mul_of_nonneg_left hv ha]
  cases k with
  | zero => exact he
  | one =>
    calc
      _ = 2*|1/e j| *(a*|(j:ℝ)|/lambdaAt a j) := by
        unfold factor
        rw [show 2*a*(j:ℝ)/(e j*lambdaAt a j)=(2*(1/e j))*(a*(j:ℝ)/lambdaAt a j) by ring,
          abs_mul,abs_mul (2:ℝ) (1/e j),abs_div (a*(j:ℝ)) _,abs_mul a (j:ℝ),abs_of_nonneg ha,
          abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2)]
      _ ≤ 2*L*(1/n) := mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) h1
        (div_nonneg (mul_nonneg ha (abs_nonneg _)) hp.le) (by positivity)
      _ = _ := by unfold highCap n;ring
  | two =>
    calc
      _ = |1/e j| *(a/lambdaAt a j) := by
        unfold factor
        rw [show a/(e j*lambdaAt a j)=(1/e j)*(a/lambdaAt a j) by ring,abs_mul,abs_of_nonneg (div_nonneg ha hp.le)]
      _ ≤ L*(1/n^2) := mul_le_mul he h2 (div_nonneg ha hp.le) hL
      _ = _ := by unfold highCap n;ring

theorem high_factor_norm (a : ℝ) (ha : 0≤a) (e : ℤ → ℝ) (L : ℝ) (hL : 0≤L)
    (hg : ∀ j, |1/e j|≤L) (N : ℕ) (H : ℝ) (hH : 0≤H)
    (hhi : ∀ j : ℤ, N<j.natAbs → |1/e j|≤H) (x : SeriesL2) (hx : High N x) (k : Power) :
    ‖factorOp a ha e L hL hg k x‖ ≤ highCap H N k * ‖x‖ := by
  unfold factorOp
  apply diagonal_on_high hx
  · cases k <;> unfold highCap <;> positivity
  · intro j hj
    simpa using high_factor_bound a ha e N j hj H hH (hhi j hj) k

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
