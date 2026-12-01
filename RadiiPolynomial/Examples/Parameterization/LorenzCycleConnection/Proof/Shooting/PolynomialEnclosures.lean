import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.StoredProof

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.FlowError

import Mathlib.Analysis.Calculus.Deriv.Prod

/-! A finite coefficient mass bounds the trajectory polynomial and
the true differential residual on the whole normalized interval. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open scoped Polynomial
open Finset Polynomial
set_option maxHeartbeats 1500000
attribute [local irreducible] stateJet variationalJet stored

private theorem eval_expansion (p : ℝ[X]) (s : Finset ℕ)
    (h : ∀ k ∉ s, p.coeff k=0) (t : ℝ) :
    p.eval t = ∑ k ∈ s, p.coeff k*t^k := by
  have he : p = ∑ k ∈ s, monomial k (p.coeff k) := by
    ext k
    simp only [finsetSum_coeff,coeff_monomial,sum_ite_eq']
    by_cases hk : k∈s
    · rw [ite_eq_left hk]
    · rw [ite_eq_right hk,h k hk]
  conv_lhs => rw [he]
  simp only [eval_finsetSum,eval_monomial]

theorem coeff_mass_bounds_eval (p : ℝ[X]) (s : Finset ℕ)
    (h : ∀ k ∉ s, p.coeff k=0) {t : ℝ} (ht : t ∈ unitTime) :
    |p.eval t| ≤ ∑ k ∈ s, |p.coeff k| := by
  rw [eval_expansion p s h]
  calc
    _ ≤ ∑ k ∈ s, |p.coeff k*t^k| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul,abs_of_nonneg (pow_nonneg ht.1 _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)

theorem state_coeff_support (h : ℝ) (x : Spatial) (d : ℕ) (k : ℕ)
    (hk : d<k) (i : Fin 3) : (jetPoly (stateJet realArithmetic h x d) i).coeff k=0 := by
  rw [jetPoly_coeff,coeff_at_ge_size _ _ _ (by rw [stateJet_size]; omega)]
  simp [realArithmetic]

theorem convolution_high_zero {a b : ℕ → ℝ} (d n : ℕ) (hn : 2*d<n)
    (ha : ∀ k>d, a k=0) (hb : ∀ k>d, b k=0) :
    realArithmetic.convolution a b n=0 := by
  rw [real_convolution_eq]
  apply sum_eq_zero
  intro k hk
  by_cases hh : d<k
  · rw [ha k hh,zero_mul]
  · rw [hb (n-k) (by omega),mul_zero]

private theorem field_high_zero {a : ℕ → Spatial} (d n : ℕ) (hn : 2*d<n)
    (h : ∀ k>d, ∀ i, a k i=0) (i : Fin 3) :
    fieldCoeff realArithmetic a n i=0 := by
  have hc (j k : Fin 3) :
      realArithmetic.convolution (fun i => a i j) (fun i => a i k) n=0 :=
    convolution_high_zero d n hn (fun k hk => h k hk j) (fun n hn => h n hn k)
  have hs : d<n := by omega
  fin_cases i
  · change fieldCoeff realArithmetic a n 0=0
    simp [fieldCoeff,h n hs,realArithmetic]
  · change fieldCoeff realArithmetic a n 1=0
    simp only [fieldCoeff,h n hs,hc]
    simp [realArithmetic]
  · change fieldCoeff realArithmetic a n 2=0
    simp only [fieldCoeff,h n hs,hc]
    simp [realArithmetic]

def statePoly (h : ℝ) (x : Spatial) : Fin 3 → ℝ[X] := jetPoly (stateJet realArithmetic h x jetDegree)

def polynomialPath (p : Fin 3 → ℝ[X]) (t : ℝ) : Spatial := fun i => (p i).eval t
def polynomialDerivative (p : Fin 3 → ℝ[X]) (t : ℝ) : Spatial := fun i => (p i).derivative.eval t

theorem polynomial_derivative (p : Fin 3 → ℝ[X]) (t : ℝ) :
    HasDerivWithinAt (polynomialPath p) (polynomialDerivative p t) unitTime t := by
  apply (hasDerivWithinAt_pi).mpr
  intro i
  exact (p i).hasDerivWithinAt _ _

theorem state_initial (h : ℝ) (x : Spatial) : polynomialPath (statePoly h x) 0=x := by
  funext i
  rw [polynomialPath,statePoly,←coeff_zero_eq_eval_zero,jetPoly_coeff,
    state_stable realArithmetic h x jetDegree 0 0 (Nat.zero_le _) le_rfl i]
  simp [stateJet,Arithmetic.coeff]

def certifiedState {j : Fin 160} {wide : Bool} (x : Spatial) (h : ℝ) : Prop :=
  (timeBox wide).Contains h ∧ ∀ i, (initialBox j wide i).Contains (x i)

theorem state_poly_bound {j : Fin 160} {wide : Bool} {x : Spatial} {h t : ℝ}
    (hX : certifiedState (j:=j) (wide:=wide) x h) (ht : t ∈ unitTime) (i : Fin 3) :
    |polynomialPath (statePoly h x) t i| ≤ 42 := by
  let p := statePoly h x i
  have he := coeff_mass_bounds_eval p (range (jetDegree+1))
    (fun k hk => state_coeff_support h x jetDegree k (by simp only [mem_range] at hk; omega) i) ht
  have hcoeff (k : ℕ) :
      (stored j (stateSlot wide) k i).Contains (p.coeff k) := by
    rw [show p.coeff k = realArithmetic.coeff (stateJet realArithmetic h x jetDegree) k i from jetPoly_coeff _ _ _]
    exact stored_state_contains j wide hX.1 hX.2 k i
  have hmass :
      (∑ n ∈ range (jetDegree+1), |p.coeff n|) ≤
        (storedPolyMass j (stateSlot wide) i:ℝ)/(FixedInterval.scale:ℝ) := by
    rw [storedPolyMass,Int.cast_sum,Finset.sum_div]
    exact sum_le_sum fun k _ => FixedInterval.abs_le_mag (hcoeff k)
  have hGate : (storedPolyMass j (stateSlot wide) i:ℝ) ≤ 42*(FixedInterval.scale:ℝ) := by
    exact_mod_cast (checked_stored_state j wide i).2.2.1
  exact he.trans (hmass.trans ((div_le_iff₀ (by norm_num [FixedInterval.scale])).mpr hGate))

theorem state_poly_defect {j : Fin 160} {wide : Bool} {x : Spatial} {h t : ℝ}
    (hX : certifiedState (j:=j) (wide:=wide) x h) (ht : t∈unitTime) :
    ‖polynomialDerivative (statePoly h x) t - h • lorenz (polynomialPath (statePoly h x) t)‖
      ≤ 1/10^17 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  let R := (statePoly h x i).derivative - C h * lorenzPoly (statePoly h x) i
  have h_eval :
      (polynomialDerivative (statePoly h x) t - h • lorenz (polynomialPath (statePoly h x) t)) i =
        R.eval t := by
    simp only [R,polynomialDerivative,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      eval_sub,eval_mul,eval_C,lorenzPoly_eval]
    rfl
  have h_high (k : ℕ) (hk : jetDegree≤k) :
      R.coeff k = -(h*fieldCoeff realArithmetic (realArithmetic.coeff
        (stateJet realArithmetic h x jetDegree)) k i) := by
    dsimp only [R]
    rw [coeff_sub,coeff_derivative,coeff_C_mul,lorenzPoly_coeff]
    simp only [statePoly,jetPoly_coeff]
    rw [coeff_at_ge_size _ _ _ (by rw [stateJet_size]; omega)]
    simp [realArithmetic]
  have hzero (k : ℕ) (hk : k ∉ Icc jetDegree (2*jetDegree)) : R.coeff k=0 := by
    by_cases h₁ : k<jetDegree
    · exact stateResidual_low h x jetDegree k h₁ i
    · rw [h_high _ (by omega)]
      have h₂ : 2*jetDegree<k := by simp only [mem_Icc] at hk; omega
      rw [field_high_zero jetDegree k h₂]
      · simp
      · intro n hn d
        simpa only [jetPoly_coeff] using state_coeff_support h x jetDegree n hn d
  rw [h_eval,Real.norm_eq_abs]
  have he := coeff_mass_bounds_eval R (Icc jetDegree (2*jetDegree)) hzero ht
  have hb : (∑ n ∈ Icc jetDegree (2*jetDegree), |R.coeff n|) ≤
      (storedStateMass j wide i:ℝ)/(FixedInterval.scale:ℝ) := by
    rw [storedStateMass,Int.cast_sum,Finset.sum_div]
    refine sum_le_sum fun n hn => ?_
    rw [h_high _ (mem_Icc.mp hn).1,abs_neg]
    have hprod := FixedInterval.mul_contains (FixedInterval.ofQ_contains hX.1)
      (fixed_fieldCoeff_contains (fun k i' => stored_state_contains j wide hX.1 hX.2 k i') n i)
    exact FixedInterval.abs_le_mag hprod
  have hN : ((10^17:ℝ)*(storedStateMass j wide i:ℝ)) ≤ (FixedInterval.scale:ℝ) := by
    exact_mod_cast (checked_stored_state j wide i).2.2.2
  have hC : (storedStateMass j wide i:ℝ)/(FixedInterval.scale:ℝ) ≤ 1/10^17 := by
    exact (div_le_div_iff₀ (by norm_num [FixedInterval.scale]) (by norm_num)).mpr (by simpa [mul_comm] using hN)
  exact he.trans (hb.trans hC)

theorem state_poly_endpoint {j : Fin 160} {wide : Bool} {x : Spatial} {h : ℝ}
    (hX : certifiedState (j:=j) (wide:=wide) x h) (i : Fin 3) :
    (storedEndpoint j (stateSlot wide) i).Contains (polynomialPath (statePoly h x) 1 i) := by
  have he := fixed_sum_contains (jetDegree+1) (fun n => stored_state_contains j wide hX.1 hX.2 n i)
  rw [real_sum_eq] at he
  have hp : polynomialPath (statePoly h x) 1 i =
      ∑ k ∈ range (jetDegree+1), realArithmetic.coeff (stateJet realArithmetic h x jetDegree) k i := by
    rw [polynomialPath,statePoly,jetPoly,eval_finsetSum,stateJet_size]
    simp only [eval_monomial,one_pow,mul_one]
  rw [hp]
  exact he

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
