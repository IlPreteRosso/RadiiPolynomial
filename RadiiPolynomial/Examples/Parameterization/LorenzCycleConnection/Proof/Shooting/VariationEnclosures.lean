import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.PolynomialEnclosures

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.SecantODE

/-! The same stored variational columns bound the secant polynomial
driven by the midpoint of any two state polynomials in the input box. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open scoped Polynomial
open Finset Polynomial
set_option maxHeartbeats 1500000
attribute [local irreducible] stateJet variationalJet stored

def midPoly (p q : Fin 3→ℝ[X]) (i : Fin 3) : ℝ[X] :=
  C (1/2) * (p i+q i)

theorem midPoly_eval (p q : Fin 3→ℝ[X]) (t : ℝ) :
    polynomialPath (midPoly p q) t = midpoint (polynomialPath p t) (polynomialPath q t) := by
  funext i
  simp only [midPoly,polynomialPath,midpoint,eval_mul,eval_C,eval_add]
  ring

def midCoefficients (p q : Fin 3→ℝ[X]) (n : ℕ) (i : Fin 3) : ℝ := (midPoly p q i).coeff n

theorem midCoefficients_contains (j : Fin 160) (h : ℝ) (x y : Spatial)
    (hx : certifiedState (j:=j) (wide:=true) x h)
    (hy : certifiedState (j:=j) (wide:=true) y h) (n : ℕ) (i : Fin 3) :
    (stored j (stateSlot true) n i).Contains
      (midCoefficients (statePoly h x) (statePoly h y) n i) := by
  have hX : (stored j (stateSlot true) n i).Contains ((statePoly h x i).coeff n) := by
    rw [statePoly,jetPoly_coeff]
    exact stored_state_contains j true hx.1 hx.2 n i
  have hY : (stored j (stateSlot true) n i).Contains ((statePoly h y i).coeff n) := by
    rw [statePoly,jetPoly_coeff]
    exact stored_state_contains j true hy.1 hy.2 n i
  simp only [midCoefficients,midPoly,coeff_C_mul,coeff_add,FixedInterval.Contains,QInterval.Contains] at *
  exact ⟨by linarith [hX.1,hY.1],by linarith [hX.2,hY.2]⟩

theorem midCoefficients_supported (h : ℝ) (x y : Spatial) (n : ℕ) (hn : jetDegree<n) (i : Fin 3) :
    midCoefficients (statePoly h x) (statePoly h y) n i=0 := by
  simp only [midCoefficients,midPoly,coeff_C_mul,coeff_add,statePoly,
    state_coeff_support h x jetDegree n hn i,state_coeff_support h y jetDegree n hn i,add_zero,mul_zero]

def columnPoly (h : ℝ) (c : ℕ→Spatial) (k : Fin 3) : Fin 3 → ℝ[X] :=
  jetPoly (variationalJet realArithmetic h c k jetDegree)

private theorem columnPoly_supported (h : ℝ) (c : ℕ→Spatial) (k i : Fin 3) (n : ℕ)
    (hn : jetDegree<n) : (columnPoly h c k i).coeff n=0 := by
  rw [columnPoly,jetPoly_coeff,coeff_at_ge_size _ _ _ (by rw [variationJet_size]; omega)]
  simp [realArithmetic]

theorem columnPoly_initial (h : ℝ) (c : ℕ→Spatial) (k : Fin 3) :
    polynomialPath (columnPoly h c k) 0 = fun i => if i=k then 1 else 0 := by
  funext i
  rw [polynomialPath,columnPoly,←coeff_zero_eq_eval_zero,jetPoly_coeff,
    variation_stable realArithmetic h c k jetDegree 0 0 (Nat.zero_le _) le_rfl i]
  rw [variationalJet]
  simp [Arithmetic.coeff,realArithmetic]
  split_ifs <;> norm_num

theorem variationPoly_eval (c z : Fin 3→ℝ[X]) (t : ℝ) (i : Fin 3) :
    (variationPoly c z i).eval t =
      lorenzLinear (polynomialPath c t) (polynomialPath z t) i := by
  rw [lorenzLinear_apply]
  fin_cases i
  · change (variationPoly c z 0).eval t =
      10*(polynomialPath z t 1-polynomialPath z t 0)
    simp [variationPoly,polynomialPath]
  · change (variationPoly c z 1).eval t =
      (28-polynomialPath c t 2)*polynomialPath z t 0-polynomialPath z t 1-
        polynomialPath c t 0*polynomialPath z t 2
    simp [variationPoly,polynomialPath]
    ring
  · change (variationPoly c z 2).eval t =
      polynomialPath c t 1*polynomialPath z t 0+
        polynomialPath c t 0*polynomialPath z t 1-(8/3)*polynomialPath z t 2
    simp [variationPoly,polynomialPath]

private theorem var_high {c z : ℕ→Spatial} {d n : ℕ} (hn : 2*d<n)
    (hc : ∀ k>d, ∀ i, c k i=0) (hz : ∀ k>d, ∀ i, z k i=0) (i : Fin 3) :
    variationCoeff realArithmetic c z n i=0 := by
  have hconv (a b : Fin 3) :
      realArithmetic.convolution (fun k => c k a) (fun k => z k b) n=0 :=
    convolution_high_zero d n hn (fun k hk => hc k hk a) (fun k hk => hz k hk b)
  have hn' : d<n := by omega
  fin_cases i <;> simp [variationCoeff,hz n hn',hconv] <;> simp [realArithmetic]

theorem columnPoly_bound {j : Fin 160} {h : ℝ} {c : ℕ→Spatial} {t : ℝ}
    (hh : (timeBox true).Contains h)
    (hc : ∀ n i, (stored j (stateSlot true) n i).Contains (c n i))
    (ht : t∈unitTime) (k : Fin 3) : ‖polynomialPath (columnPoly h c k) t‖≤2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  rw [Real.norm_eq_abs]
  let p := columnPoly h c k i
  have hEval := coeff_mass_bounds_eval p (range (jetDegree+1))
      (fun n hn => columnPoly_supported h c k i n (by simp only [mem_range] at hn; omega)) ht
  have hsum : (∑ n ∈ range (jetDegree+1), |p.coeff n|) ≤
      (storedPolyMass j (columnSlot k) i:ℝ)/(FixedInterval.scale:ℝ) := by
    rw [storedPolyMass,Int.cast_sum,Finset.sum_div]
    refine sum_le_sum fun n _ => ?_
    have H := FixedInterval.abs_le_mag (stored_var_contains j k hh hc n i)
    simpa only [p,columnPoly,jetPoly_coeff] using H
  have hG : (storedPolyMass j (columnSlot k) i:ℝ) ≤ 2*(FixedInterval.scale:ℝ) := by
    exact_mod_cast (checked_stored_var j k i).2.2.1
  exact hEval.trans (hsum.trans ((div_le_iff₀ (by norm_num [FixedInterval.scale])).mpr hG))

theorem columnPoly_defect {j : Fin 160} {h t : ℝ} {c : Fin 3→ℝ[X]}
    (hh : (timeBox true).Contains h)
    (hc : ∀ n i, (stored j (stateSlot true) n i).Contains ((c i).coeff n))
    (hs : ∀ n>jetDegree, ∀ i, (c i).coeff n=0)
    (ht : t∈unitTime) (k : Fin 3) :
    let v := columnPoly h (fun n i => (c i).coeff n) k
    ‖polynomialDerivative v t - h • lorenzLinear (polynomialPath c t) (polynomialPath v t)‖ ≤ 1/10^17 := by
  let c' := fun n i => (c i).coeff n
  let v := columnPoly h c' k
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  let r := (v i).derivative-C h*variationPoly c v i
  have hEval :
      (polynomialDerivative v t - h • lorenzLinear (polynomialPath c t) (polynomialPath v t)) i = r.eval t := by
    simp only [r,polynomialDerivative,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,eval_sub,eval_mul,eval_C,variationPoly_eval]
  have hHigh (n : ℕ) (hn : jetDegree≤n) :
      r.coeff n=-(h*variationCoeff realArithmetic c' (fun n i => (v i).coeff n) n i) := by
    simp only [r,coeff_sub,coeff_derivative,coeff_C_mul,variationPoly_coeff,c']
    rw [columnPoly_supported h c' k i (n+1) (by omega)]
    simp
  have hZero (n : ℕ) (hn : n∉Icc jetDegree (2*jetDegree)) : r.coeff n=0 := by
    by_cases hN : n<jetDegree
    · simp only [r,v,columnPoly,coeff_sub,coeff_derivative,coeff_C_mul,variationPoly_coeff,jetPoly_coeff]
      rw [variation_recurrence _ _ _ _ _ hN,sub_self]
    · rw [hHigh _ (by omega)]
      have hM : 2*jetDegree<n := by simp only [mem_Icc] at hn; omega
      rw [var_high hM hs (fun n hn i => columnPoly_supported h c' k i n hn)]
      simp
  rw [Real.norm_eq_abs]
  change |(polynomialDerivative v t - h • lorenzLinear (polynomialPath c t) (polynomialPath v t)) i| ≤ _
  rw [hEval]
  have hsum : (∑ n ∈ Icc jetDegree (2*jetDegree), |r.coeff n|) ≤
      (storedVarMass j k i:ℝ)/(FixedInterval.scale:ℝ) := by
    rw [storedVarMass,Int.cast_sum,Finset.sum_div]
    refine sum_le_sum fun n hn => ?_
    rw [hHigh _ (mem_Icc.mp hn).1,abs_neg]
    have hv : ∀ n i, (stored j (columnSlot k) n i).Contains ((v i).coeff n) := by
      intro n i
      rw [show (v i).coeff n=realArithmetic.coeff (variationalJet realArithmetic h c' k jetDegree) n i
        from jetPoly_coeff _ _ _]
      exact stored_var_contains j k hh hc n i
    have he := FixedInterval.mul_contains (FixedInterval.ofQ_contains hh)
      (fixed_variationCoeff_contains hc hv n i)
    exact FixedInterval.abs_le_mag he
  have hN : ((10^17:ℝ)*(storedVarMass j k i:ℝ)) ≤ (FixedInterval.scale:ℝ) := by
    exact_mod_cast (checked_stored_var j k i).2.2.2
  have hC : (storedVarMass j k i:ℝ)/(FixedInterval.scale:ℝ) ≤ 1/10^17 := by
    exact (div_le_div_iff₀ (by norm_num [FixedInterval.scale]) (by norm_num)).mpr (by simpa [mul_comm] using hN)
  exact (coeff_mass_bounds_eval r _ hZero ht).trans (hsum.trans hC)

theorem columnPoly_endpoint {j : Fin 160} {h : ℝ} {c : ℕ→Spatial}
    (hh : (timeBox true).Contains h)
    (hc : ∀ n i, (stored j (stateSlot true) n i).Contains (c n i))
    (k i : Fin 3) :
    (storedEndpoint j (columnSlot k) i).Contains (polynomialPath (columnPoly h c k) 1 i) := by
  have he := fixed_sum_contains (jetDegree+1) (fun n => stored_var_contains j k hh hc n i)
  rw [real_sum_eq] at he
  have hp : polynomialPath (columnPoly h c k) 1 i =
      ∑ n ∈ range (jetDegree+1), realArithmetic.coeff (variationalJet realArithmetic h c k jetDegree) n i := by
    rw [polynomialPath,columnPoly,jetPoly,eval_finsetSum,variationJet_size]
    simp only [eval_monomial,one_pow,mul_one]
  rw [hp]
  exact he

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
