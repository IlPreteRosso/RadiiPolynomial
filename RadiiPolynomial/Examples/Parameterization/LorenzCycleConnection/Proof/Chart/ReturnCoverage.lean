import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ReturnCoverageArithmetic

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ShiftedReturn

/-! From sampled bounded homological returns to every Taylor order.
High orders retain a reciprocal-order estimate for the first moment. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

variable (ν : PosReal)

def GoodReturn (ω ell : ℝ) (B : Stage ν→L[ℂ] Stage ν) (n : ℕ) (G : ℝ) : Prop :=
  ∃ R : Stage ν→L[ℂ] Stage ν,
    ‖R‖≤G ∧ ∀ x f : Stage ν, HomologicalEq ω ell n B x f ↔ x=R f

theorem complete_order_returns (o : Label) (ω ell : ℝ) (B : Stage ν→L[ℂ] Stage ν)
    (hAbs : (absRateLo o:ℝ)≤|ell| ∧ |ell|≤(absRateHi o:ℝ))
    (hB : ‖B‖≤(fieldBound o:ℝ))
    (hsample : ∀ q∈sampleCaps o, GoodReturn ν ω ell B q.1 (q.2:ℝ)) :
    ∃ R : ℕ→Stage ν→L[ℂ] Stage ν,
      (∀ n≥2, ∀ x f, HomologicalEq ω ell n B x f ↔ x=R n f) ∧
      (∀ n, 2≤n → n≤cutoff o → ‖R n‖≤(returnCap o n:ℝ)) ∧
      (∀ n>cutoff o, ‖R n‖≤(tailCap o:ℝ)) ∧
      ∃ U : ℝ, 0≤U ∧ ∀ n>cutoff o, (n:ℝ)*‖R n‖≤U := by
  have hC := cover o
  have hL : 0<(absRateLo o:ℝ) := by exact_mod_cast hC.1
  have hF : 0≤(fieldBound o:ℝ) := by exact_mod_cast hC.2.1
  have hEll : ell≠0 := abs_pos.mp (hL.trans_le hAbs.1)
  let d (n : ℕ) : ℝ := (n:ℝ)*(absRateLo o:ℝ)-(fieldBound o:ℝ)
  have d_eq (n : ℕ) : d n=(gap o n:ℝ) := by simp [d,gap]
  have hGap (n : ℕ) : d n≤(n:ℝ)*|ell|-‖B‖ := by
    exact sub_le_sub (mul_le_mul_of_nonneg_left hAbs.1 (Nat.cast_nonneg _)) hB
  have analytic (n : ℕ) (hn : 2≤n) (hd : 0<d n) :
      GoodReturn ν ω ell B n (1/d n) := by
    obtain ⟨R,hR,he⟩ := large_return ν ω ell (by omega : 0<n) hEll B
      (by linarith [hGap n] : ‖B‖ < (n:ℝ)*|ell|)
    exact ⟨R,hR.trans (one_div_le_one_div_of_le hd (hGap n)),he⟩
  have hLow (n : ℕ) (hn : 2≤n) (hN : n≤cutoff o) :
      GoodReturn ν ω ell B n (returnCap o n:ℝ) := by
    rcases hC.2.2.2 ⟨n,by omega⟩ hn with h | ⟨g,hg⟩
    · have hp : 0<d n := by rw [d_eq];exact_mod_cast h.1
      have hb : 1/d n≤(returnCap o n:ℝ) := by rw [d_eq];exact_mod_cast h.2
      obtain ⟨R,hR,he⟩:=analytic n hn hp
      exact ⟨R,hR.trans hb,he⟩
    · let a := (sampleCaps o)[g.val]
      have hm : a∈sampleCaps o := List.getElem_mem _
      obtain ⟨R,hR,he⟩ := hsample a hm
      have hG : 0≤(a.2:ℝ) := by exact_mod_cast hg.1
      have cost : |((n:ℝ)-(a.1:ℝ))*ell| *(a.2:ℝ)≤(shiftCost o n a:ℝ) := by
        have he : ((((n:ℤ)-(a.1:ℤ)).natAbs:ℚ):ℝ)=|(n:ℝ)-(a.1:ℝ)| := by
          rw [Rat.cast_natCast]
          let m : ℤ := (n:ℤ)-(a.1:ℤ)
          have hM : (m.natAbs:ℝ)=|(m:ℝ)| := by
            rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
          change (m.natAbs:ℝ)=_
          rw [hM]
          simp [m]
        rw [abs_mul]
        simp only [shiftCost,Rat.cast_mul,he]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hAbs.2 (abs_nonneg _)) hG
      have hlt : (shiftCost o n a:ℝ)<1 := by exact_mod_cast hg.2.1
      have hc : (a.2:ℝ)/(1-(shiftCost o n a:ℝ))≤(returnCap o n:ℝ) := by exact_mod_cast hg.2.2
      obtain ⟨T,hT,hTe⟩:=return_shift (m:=a.1) (n:=n) hR (cost.trans_lt hlt) he
      exact ⟨T,(hT.trans (div_le_div_of_nonneg_left hG (sub_pos.mpr hlt) (sub_le_sub_left cost 1))).trans hc,hTe⟩
  have tailStart : 0<d (cutoff o+1) := by rw [d_eq];exact_mod_cast hC.2.2.1.1
  have tailBudget : 1/d (cutoff o+1)≤(tailCap o:ℝ) := by
    rw [d_eq];exact_mod_cast hC.2.2.1.2
  have d_le (n : ℕ) (hn : cutoff o<n) : d (cutoff o+1)≤d n := by
    dsimp [d]
    apply sub_le_sub_right
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hL.le
  have hHigh (n : ℕ) (hn : cutoff o<n) (hn' : 2≤n) :
      GoodReturn ν ω ell B n (1/d n) := analytic n hn' (tailStart.trans_le (d_le n hn))
  have hCut : 1≤cutoff o := by cases o <;> decide
  let g (n : ℕ) : ℝ := if n≤cutoff o then (returnCap o n:ℝ) else 1/d n
  have hall (n : ℕ) : ∃ R : Stage ν→L[ℂ] Stage ν, 2≤n →
      ‖R‖≤g n ∧ ∀ x f, HomologicalEq ω ell n B x f ↔ x=R f := by
    by_cases hn : 2≤n
    · by_cases hN : n≤cutoff o
      · simpa only [g,ite_eq_left hN,hn,true_implies,GoodReturn] using hLow n hn hN
      · simpa only [g,ite_eq_right hN,hn,true_implies,GoodReturn] using hHigh n (lt_of_not_ge hN) hn
    · exact ⟨0,fun h=>False.elim (hn h)⟩
  choose R hR using hall
  refine ⟨R,fun n hn=>(hR n hn).2,?_,?_,?_⟩
  · intro n hn hN
    simpa only [g,ite_eq_left hN] using (hR n hn).1
  · intro n hN
    have hs := (hR n (by omega)).1
    dsimp only [g] at hs
    rw [ite_eq_right (not_le.mpr hN)] at hs
    exact hs.trans ((one_div_le_one_div_of_le tailStart (d_le n hN)).trans tailBudget)
  · let N := cutoff o+1
    refine ⟨(N:ℝ)/d N,div_nonneg (Nat.cast_nonneg _) tailStart.le,?_⟩
    intro n hn
    have hs := (hR n (by omega)).1
    dsimp only [g] at hs
    rw [ite_eq_right (not_le.mpr hn)] at hs
    apply (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans
    rw [mul_one_div]
    apply (div_le_div_iff₀ (tailStart.trans_le (d_le n hn)) tailStart).mpr
    dsimp [d]
    have hNN : (N:ℝ)≤n := by exact_mod_cast hn
    nlinarith only [mul_le_mul_of_nonneg_right hNN hF]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
