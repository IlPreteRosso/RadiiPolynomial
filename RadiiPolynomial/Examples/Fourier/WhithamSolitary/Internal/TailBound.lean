import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.KernelRepresentation
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.HighDiagonal
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative

def composedMoment (W : Kernel) (s : Finset ℤ) (u : ℤ → ℂ) (k : Power) : Kernel :=
  W * kernel s (fun r => moment k r * u r)

def leadingDefect (W C₀ : Kernel) (β : ℝ) : Kernel := 1-W+(2*(β:ℂ)) • C₀

theorem represented_moment (s : Finset ℤ) (u : ℤ → ℂ) (a : ℝ) (ha : 0≤a) (e : ℤ → ℝ)
    (L : ℝ) (hL : 0≤L) (hg : ∀ j, |1/e j|≤L) (W : Kernel) (k : Power) (x : SeriesL2) :
    represent W (splitTerm s u a ha e L hL hg k x) =
    represent (composedMoment W s u k) (factorOp a ha e L hL hg k x) := by
  rw [composedMoment,map_mul,splitTerm,ContinuousLinearMap.comp_apply,←represent_kernel]
  rfl

theorem tail_split (s : Finset ℤ) (u : ℤ → ℂ) (a : ℝ) (ha : 0≤a) (e : ℤ → ℝ)
    (L : ℝ) (hL : 0≤L) (hg : ∀ j, |1/e j|≤L) (W : Kernel) (β : ℝ) (x : SeriesL2) :
    x - represent W (seriesDerivative s u a ha e L hL hg x) =
      represent (leadingDefect W (composedMoment W s u .zero) β) x -
      (2:ℂ) • (represent (composedMoment W s u .zero) (factorOp a ha e L hL hg .zero x + (β:ℂ) • x) +
        represent (composedMoment W s u .one) (factorOp a ha e L hL hg .one x) +
        represent (composedMoment W s u .two) (factorOp a ha e L hL hg .two x)) := by
  simp only [split_derivative,leadingDefect,map_add,map_sub,map_smul,map_one,add_apply,sub_apply,smul_apply,
    ContinuousLinearMap.id_apply,one_apply_eq_self,represented_moment,smul_add,←smul_smul]
  abel

private theorem zero_shift (a : ℝ) (ha : 0≤a) (e : ℤ → ℝ) (L : ℝ) (hL : 0≤L)
    (hg : ∀ j, |1/e j|≤L) (β H : ℝ) (hH : 0≤H) (N : ℕ)
    (bound : ∀ j : ℤ, N<j.natAbs → |1/e j+β|≤H) (x : SeriesL2) (hx : High N x) :
    ‖factorOp a ha e L hL hg .zero x + (β:ℂ) • x‖ ≤ H*‖x‖ := by
  let f := fun j => ((1/e j+β:ℝ):ℂ)
  have hb (j : ℤ) : ‖f j‖ ≤ L+|β| := by
    change ‖((1/e j+β:ℝ):ℂ)‖≤_
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add (hg j) le_rfl)
  have hspec (j : ℤ) (hj : N<j.natAbs) : ‖f j‖ ≤ H := by
    change ‖((1/e j+β:ℝ):ℂ)‖ ≤ H
    rw [Complex.norm_real,Real.norm_eq_abs];exact bound j hj
  have hz : factorOp a ha e L hL hg .zero x + (β:ℂ) • x =
      diagonalOperator f _ (add_nonneg hL (abs_nonneg _)) hb x := by
    ext j
    change ((1/e j:ℝ):ℂ)*x j + (β:ℂ)*x j = ((1/e j+β:ℝ):ℂ)*x j
    push_cast;ring
  rw [hz];exact diagonal_on_high hx _ _ _ hb _ hH hspec

private theorem represented_le (C : Kernel) (v x : SeriesL2) (b : ℝ) (hb : ‖v‖≤b*‖x‖) :
    ‖represent C v‖ ≤ kernelMass C * b * ‖x‖ := by
  have hp := (norm_nonneg (represent C)).trans (represent_norm C)
  exact ((represent C).le_opNorm _).trans ((mul_le_mul (represent_norm C) hb (norm_nonneg _) hp).trans_eq (by ring))

def qqBudget (W : Kernel) (s : Finset ℤ) (u : ℤ → ℂ) (β H L : ℝ) (N : ℕ) :=
  kernelMass (leadingDefect W (composedMoment W s u .zero) β) +
    2*(kernelMass (composedMoment W s u .zero)*H +
      kernelMass (composedMoment W s u .one)*highCap L N .one +
      kernelMass (composedMoment W s u .two)*highCap L N .two)

private theorem three_norms (x y z : SeriesL2) : ‖x+y+z‖≤‖x‖+‖y‖+‖z‖ :=
  (norm_add_le (x+y) z).trans (add_le_add (norm_add_le x y) le_rfl)

theorem high_block_bound (s : Finset ℤ) (u : ℤ → ℂ) (a : ℝ) (ha : 0≤a) (e : ℤ → ℝ)
    (L : ℝ) (hL : 0≤L) (hg : ∀ j, |1/e j|≤L) (W : Kernel) (β H E : ℝ) (hH : 0≤H) (hE : 0≤E)
    (N : ℕ) (bH : ∀ j : ℤ, N<j.natAbs → |1/e j+β|≤H) (bE : ∀ j : ℤ, N<j.natAbs → |1/e j|≤E)
    (x : SeriesL2) (hx : High N x) :
    ‖x-represent W (seriesDerivative s u a ha e L hL hg x)‖ ≤ qqBudget W s u β H E N * ‖x‖ := by
  rw [tail_split s u a ha e L hL hg W β x]
  apply (norm_sub_le _ _).trans
  have h0:=represented_le (composedMoment W s u .zero) _ x H (zero_shift a ha e L hL hg β H hH N bH x hx)
  have h1:=represented_le (composedMoment W s u .one) _ x _ (high_factor_norm a ha e L hL hg N E hE bE x hx .one)
  have h2:=represented_le (composedMoment W s u .two) _ x _ (high_factor_norm a ha e L hL hg N E hE bE x hx .two)
  have hn := represented_le (leadingDefect W (composedMoment W s u .zero) β) x x 1 (by simp)
  rw [norm_smul,Complex.norm_ofNat]
  apply (add_le_add hn (mul_le_mul_of_nonneg_left ((three_norms _ _ _).trans (add_le_add (add_le_add h0 h1) h2)) (by norm_num : (0:ℝ)≤2))).trans_eq
  unfold qqBudget;ring

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
