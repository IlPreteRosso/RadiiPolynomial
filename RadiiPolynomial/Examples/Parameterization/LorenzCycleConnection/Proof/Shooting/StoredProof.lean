import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.StoredChecks

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.RealJets

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.FixedJets

/-! The checked rowwise recurrence identifies the stored integer boxes
with the same jet expressions used to define the real polynomials. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open FixedInterval

private theorem convolution_agree (u v a b : ℕ→FixedInterval) (n : ℕ)
    (hu : ∀ k≤n, u k=a k) (hv : ∀ k≤n, v k=b k) :
    art.convolution u v n=art.convolution a b n := by
  unfold Arithmetic.convolution Arithmetic.sum
  congr 1
  apply List.map_congr_left
  intro k hk
  have h : k≤n := by simpa only [List.mem_range,Nat.lt_succ_iff] using hk
  rw [hu k h,hv _ (by omega)]

private theorem field_agree (u v : ℕ→Fin 3→FixedInterval) (n : ℕ)
    (h : ∀ k≤n, ∀ i, u k i=v k i) (i : Fin 3) :
    fieldCoeff art u n i=fieldCoeff art v n i := by
  have hc (a b : Fin 3) :
      art.convolution (fun k => u k a) (fun k => u k b) n =
        art.convolution (fun k => v k a) (fun k => v k b) n :=
    convolution_agree _ _ _ _ n (fun k hk => h k hk a) (fun k hk => h k hk b)
  fin_cases i <;> simp only [fieldCoeff,h n le_rfl,hc]

private theorem var_agree (s t u v : ℕ→Fin 3→FixedInterval) (n : ℕ)
    (hs : ∀ k≤n, ∀ i, s k i=t k i) (hu : ∀ k≤n, ∀ i, u k i=v k i) (i : Fin 3) :
    variationCoeff art s u n i=variationCoeff art t v n i := by
  have hc (a b : Fin 3) :
      art.convolution (fun k => s k a) (fun k => u k b) n =
        art.convolution (fun k => t k a) (fun k => v k b) n :=
    convolution_agree _ _ _ _ n (fun k hk => hs k hk a) (fun k hk => hu k hk b)
  fin_cases i <;> simp only [variationCoeff,hu n le_rfl,hc]

private theorem stored_state_prefix (j : Fin 160) (wide : Bool) (d : ℕ) (hd : d≤jetDegree) :
    ∀ k≤d, ∀ i, art.coeff (stateJet art (intTime wide) (fun a => ofQ (initialBox j wide a)) d) k i =
      stored j (stateSlot wide) k i := by
  induction d with
  | zero =>
      intro k hk i
      have he : k=0 := by omega
      subst k
      exact (eq_of_sameEnds (checked_stored_state j wide i).1).symm
  | succ d ih =>
      intro k hk i
      by_cases h : k=d+1
      · subst k
        let q := stateJet art (intTime wide) (fun a => ofQ (initialBox j wide a)) d
        rw [stateJet,←stateJet_size art (intTime wide) (fun a => ofQ (initialBox j wide a)) d,coeff_push_same]
        change mul (mul (intTime wide) (point (1/((d:ℚ)+1)))) (fieldCoeff art (art.coeff q) d i) =
          stored j (stateSlot wide) q.size i
        rw [field_agree _ _ d (ih (by omega)),show q.size=d+1 from stateJet_size _ _ _ _]
        have hd' : d<20 := by unfold jetDegree at hd; omega
        exact (eq_of_sameEnds ((checked_stored_state j wide i).2.1 ⟨d,hd'⟩)).symm
      · rw [stateJet,coeff_push_other _ _ _ k (by rw [stateJet_size]; exact h)]
        exact ih (by omega) k (by omega) i

theorem stored_state_eq (j : Fin 160) (wide : Bool) (n : ℕ) (i : Fin 3) :
    stored j (stateSlot wide) n i =
      art.coeff (stateJet art (intTime wide) (fun a => ofQ (initialBox j wide a)) jetDegree) n i := by
  by_cases h : n≤jetDegree
  · exact (stored_state_prefix j wide jetDegree le_rfl n h i).symm
  · rw [stored,ite_eq_right h,coeff_at_ge_size _ _ _ (by rw [stateJet_size]; omega)]
    apply eq_of_sameEnds
    simp [sameEnds, art, FixedInterval.point, ofQ, QInterval.point]

private theorem stored_var_prefix (j : Fin 160) (s : Fin 3) (d : ℕ) (hd : d≤jetDegree) :
    ∀ k≤d, ∀ i, art.coeff (variationalJet art (intTime true) (stored j (stateSlot true)) s d) k i =
      stored j (columnSlot s) k i := by
  induction d with
  | zero =>
      intro k hk i
      have he : k=0 := by omega
      subst k
      exact (eq_of_sameEnds (checked_stored_var j s i).1).symm
  | succ d ih =>
      intro k hk i
      by_cases h : k=d+1
      · subst k
        let q := variationalJet art (intTime true) (stored j (stateSlot true)) s d
        rw [variationalJet,←variationJet_size art (intTime true) (stored j (stateSlot true)) s d,coeff_push_same]
        change mul (mul (intTime true) (point (1/((d:ℚ)+1))))
          (variationCoeff art (stored j (stateSlot true)) (art.coeff q) d i) =
          stored j (columnSlot s) q.size i
        rw [var_agree _ _ _ _ d (fun _ _ _ => rfl) (ih (by omega)),
          show q.size=d+1 from variationJet_size _ _ _ _ _]
        have hd' : d<20 := by unfold jetDegree at hd; omega
        exact (eq_of_sameEnds ((checked_stored_var j s i).2.1 ⟨d,hd'⟩)).symm
      · rw [variationalJet,coeff_push_other _ _ _ k (by rw [variationJet_size]; exact h)]
        exact ih (by omega) k (by omega) i

theorem stored_var_eq (j : Fin 160) (s : Fin 3) (n : ℕ) (i : Fin 3) :
    stored j (columnSlot s) n i =
      art.coeff (variationalJet art (intTime true) (stored j (stateSlot true)) s jetDegree) n i := by
  by_cases h : n≤jetDegree
  · exact (stored_var_prefix j s jetDegree le_rfl n h i).symm
  · rw [stored,ite_eq_right h,coeff_at_ge_size _ _ _ (by rw [variationJet_size]; omega)]
    apply eq_of_sameEnds
    simp [sameEnds, art, FixedInterval.point, ofQ, QInterval.point]

theorem stored_state_contains (j : Fin 160) (wide : Bool) {h : ℝ} {x : Spatial}
    (ht : (timeBox wide).Contains h) (hx : ∀ i, (initialBox j wide i).Contains (x i)) (n : ℕ) (i : Fin 3) :
    (stored j (stateSlot wide) n i).Contains
      (realArithmetic.coeff (stateJet realArithmetic h x jetDegree) n i) := by
  rw [stored_state_eq]
  exact fixed_stateJet_contains (ofQ_contains ht) (fun i => ofQ_contains (hx i)) jetDegree n i

theorem stored_var_contains (j : Fin 160) (k : Fin 3) {h : ℝ} {c : ℕ→Spatial}
    (ht : (timeBox true).Contains h) (hc : ∀ n i, (stored j (stateSlot true) n i).Contains (c n i)) (n : ℕ) (i : Fin 3) :
    (stored j (columnSlot k) n i).Contains
      (realArithmetic.coeff (variationalJet realArithmetic h c k jetDegree) n i) := by
  rw [stored_var_eq]
  exact fixed_variationalJet_contains (ofQ_contains ht) hc k jetDegree n i

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
