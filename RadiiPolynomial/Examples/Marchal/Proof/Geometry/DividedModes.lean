import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ChebParameterLipschitz
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open RadiiPolynomial.Examples.Marchal.Internal.Validation RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier RadiiPolynomial.Examples.Marchal
open Polynomial Polynomial.Chebyshev
open scoped ComplexConjugate
noncomputable section

theorem U_bounds (n : ℤ) (s : ℝ) (hs : |s|≤1) :
    |(U ℝ (n-1)).eval s|≤(n.natAbs:ℝ) ∧
    |(U ℝ (n-1)).derivative.eval s|≤(n.natAbs:ℝ)*((n.natAbs:ℝ)^2-1)/3 := by
  by_cases hn:n=0
  · subst n;norm_num
  have hpos : 0 < |(n:ℝ)|:=abs_pos.mpr (by exact_mod_cast hn)
  have hpow: |(n:ℝ)|^2=(n:ℝ)^2:=sq_abs _
  have h₁:=abs_iterate_derivative_T_real_le n 1 hs
  have h₂:=abs_iterate_derivative_T_real_le n 2 hs
  simp only [Function.iterate_one,derivative_T_eval_one] at h₁
  rw [T_derivative_eq_U,eval_mul,eval_intCast,abs_mul] at h₁
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply] at h₂
  simp only [T_derivative_eq_U,derivative_mul,derivative_intCast,zero_mul,zero_add,eval_mul,eval_intCast,abs_mul] at h₂
  have hE:=derivative_U_eval_one_eq_div (𝔽:=ℝ) (n-1)
  rw [hE] at h₂
  simp only [Int.cast_sub,Int.cast_one] at h₂
  rw [Nat.cast_natAbs,Int.cast_abs]
  constructor
  · apply (mul_le_mul_iff_right₀ hpos).mp
    simpa [←pow_two,sq_abs] using h₁
  · apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      _ ≤ _ := h₂
      _ = _ := by rw [show |(n:ℝ)| *(|(n:ℝ)| *(|(n:ℝ)|^2-1)/3)=|(n:ℝ)|^2*(|(n:ℝ)|^2-1)/3 by ring,hpow];ring

/-- Fixed budget for evaluating the first two divided observations at the
time weight 11/10. Both constants give slack for the actual geometric test. -/
theorem exponential_mode_budget (n:ℕ) :
    (n:ℝ)≤10*(11/10:ℝ)^n ∧ (n:ℝ)^3≤10000*(11/10:ℝ)^n := by
  have hk : ∀ m:Fin 41, (m.val:ℚ)≤10*(11/10:ℚ)^m.val ∧ (m.val:ℚ)^3≤10000*(11/10:ℚ)^m.val := by decide +kernel
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases hn:n<40
    · have e:=hk ⟨n+1,by omega⟩
      change ((n+1:ℕ):ℚ)≤10*(11/10:ℚ)^(n+1) ∧ ((n+1:ℕ):ℚ)^3≤10000*(11/10:ℚ)^(n+1) at e
      constructor
      · have h:=Rat.cast_le (K:=ℝ) |>.mpr e.1; push_cast at h;simpa only [Nat.cast_add_one] using h
      · have h:=Rat.cast_le (K:=ℝ) |>.mpr e.2; push_cast at h;simpa only [Nat.cast_add_one] using h
    · have h40:(40:ℝ)≤n := by exact_mod_cast (by omega:40≤n)
      have h1:(n:ℝ)+1≤(11/10:ℝ)*n := by linarith
      have h3:((n:ℝ)+1)^3≤(11/10:ℝ)*(n:ℝ)^3 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h40) (sq_nonneg (n:ℝ)),
          mul_nonneg (sub_nonneg.mpr h40) (Nat.cast_nonneg (α:=ℝ) n)]
      push_cast
      rw [pow_succ]
      constructor <;> nlinarith [ih.1,ih.2]

def quarter (k:ℤ) : ℂ := -Complex.I*phase (Real.pi/2) k
theorem quarter_norm (k:ℤ) : ‖quarter k‖=1 := by simp [quarter,phase_norm]

def dividedAtom (s:ℝ) (k:ℤ) : ℂ := quarter k * ((U ℝ (k-1)).eval s:ℝ)
def slopeAtom (s:ℝ) (k:ℤ) : ℂ := quarter k * ((U ℝ (k-1)).derivative.eval s:ℝ)

local instance : Fact (1≤(sourceWeight:ℝ)) := ⟨by change (1:ℝ)≤11/10;norm_num⟩

theorem divided_budget (s:ℝ) (hs:|s|≤1) (k:ℤ) :
    ‖dividedAtom s k‖≤10*FiberTrivialization.weight (E:=geomFiberZ ℂ sourceWeight) k := by
  rw [dividedAtom,norm_mul,quarter_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,geomFiberZ_weight]
  exact (U_bounds k s hs).1.trans (exponential_mode_budget k.natAbs).1

theorem slope_budget (s:ℝ) (hs:|s|≤1) (k:ℤ) :
    ‖slopeAtom s k‖≤10000*FiberTrivialization.weight (E:=geomFiberZ ℂ sourceWeight) k := by
  have h: |(U ℝ (k-1)).derivative.eval s|≤10000*(11/10:ℝ)^k.natAbs := by
    apply (U_bounds k s hs).2.trans
    apply le_trans _ (exponential_mode_budget k.natAbs).2
    nlinarith [show 0≤(k.natAbs:ℝ)^3 by positivity, Nat.cast_nonneg (α:=ℝ) k.natAbs]
  rw [slopeAtom,norm_mul,quarter_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,geomFiberZ_weight]
  exact h

def divided (s:ℝ) (hs:|s|≤1) : FourierL1 sourceWeight →L[ℂ] ℂ :=
  liftCLM (dividedAtom s) 10 (divided_budget s hs)
def dividedSlope (s:ℝ) (hs:|s|≤1) : FourierL1 sourceWeight →L[ℂ] ℂ :=
  liftCLM (slopeAtom s) 10000 (slope_budget s hs)

end
end RadiiPolynomial.Examples.Marchal.Internal.Geometry
