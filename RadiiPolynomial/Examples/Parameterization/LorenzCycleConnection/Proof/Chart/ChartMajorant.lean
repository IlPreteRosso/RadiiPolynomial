import Mathlib.Analysis.Normed.Ring.InfiniteSum

import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Tactic

/-! Summability from the triangular homological recurrence. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
open Finset

def conv (a b : ℕ→ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal n, a p.1*b p.2

def low (N : ℕ) (a : ℕ→ℝ) (n : ℕ) : ℝ := if n≤N then a n else 0
def high (N : ℕ) (a : ℕ→ℝ) (n : ℕ) : ℝ := if N<n then a n else 0
def window (N M : ℕ) (a : ℕ→ℝ) (n : ℕ) : ℝ := if N<n ∧ n≤M then a n else 0

private theorem conv_nonneg {a b : ℕ→ℝ} (ha : ∀ n, 0≤a n) (hb : ∀ n, 0≤b n) (n : ℕ) :
    0 ≤ conv a b n := sum_nonneg fun _p _ => mul_nonneg (ha _) (hb _)

private theorem cut_nonneg (a : ℕ→ℝ) (ha : ∀ n, 0≤a n) (n N M : ℕ) :
    0≤low N a n ∧ 0≤high N a n ∧ 0≤window N M a n := by
  unfold low high window
  split_ifs <;> simp_all []

private theorem low_summable (a : ℕ→ℝ) (N : ℕ) : Summable (low N a) :=
  summable_of_ne_finset_zero (s:=range (N+1)) fun n hn => by
    have hh : ¬n≤N := by simp only [mem_range] at hn; omega
    rw [low,ite_eq_right hh]

private theorem window_summable (a : ℕ→ℝ) (N M : ℕ) : Summable (window N M a) :=
  summable_of_ne_finset_zero (s:=range (M+1)) fun n hn => by
    have hh : ¬(N<n ∧ n≤M) := by simp only [mem_range] at hn; omega
    rw [window,ite_eq_right hh]

private theorem conv_summable {a b : ℕ→ℝ} (ha : Summable a) (hb : Summable b)
    (ha₀ : ∀ n, 0≤a n) (hb₀ : ∀ n, 0≤b n) :
    Summable (conv a b) := by
  unfold conv
  apply summable_sum_mul_antidiagonal_of_summable_norm'
    (by simpa only [Real.norm_of_nonneg (ha₀ _)] using ha) ha
    (by simpa only [Real.norm_of_nonneg (hb₀ _)] using hb) hb

private theorem conv_tsum {a b : ℕ→ℝ} (ha : Summable a) (hb : Summable b)
    (ha₀ : ∀ n, 0≤a n) (hb₀ : ∀ n, 0≤b n) :
    (∑' n,conv a b n)=(∑' n,a n)*(∑' n,b n) := by
  symm
  apply tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
  · exact ha.congr (fun n => (Real.norm_of_nonneg (ha₀ n)).symm)
  · exact hb.congr (fun n => (Real.norm_of_nonneg (hb₀ n)).symm)

private theorem conv_cutoff (a : ℕ→ℝ) {N M n : ℕ}
    (hN : N≤M) (hn : n≤M+1) (ha : a 0=0) :
    conv a a n=conv (low N a+window N M a) (low N a+window N M a) n := by
  have hcut (k : ℕ) : (low N a+window N M a) k=low M a k := by
    simp only [Pi.add_apply,low,window]
    split_ifs <;> simp_all <;> omega
  unfold conv
  refine sum_congr rfl fun ⟨i,j⟩ h => ?_
  have hp : i+j=n := by simpa [Finset.mem_antidiagonal] using h
  rw [hcut,hcut]
  by_cases hi : i≤M
  · rw [low,ite_eq_left hi]
    by_cases hj : j≤M
    · rw [low,ite_eq_left hj]
    · have hi0 : i=0 := by omega
      simp [hi0,ha]
  · have hj0 : j=0 := by omega
    have hlow : low M a 0=0 := by simp [low,ha]
    simp [hj0,ha,hlow]

private theorem conv_distribute (a b : ℕ→ℝ) (n : ℕ) :
    conv (a+b) (a+b) n = conv a a n+conv a b n+conv b a n+conv b b n := by
  simp only [conv,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
  ring

/-- The exact triangular recurrence and a finite forcing estimate
certify the whole high-order tail. -/
theorem tail_majorant (a : ℕ→ℝ) (N : ℕ) (C F G r : ℝ)
    (ha : ∀ n, 0≤a n) (ha0 : a 0=0) (hC : 0≤C) (hG : 0≤G) (hr : 0≤r)
    (hlead : (∑' n, low N a n)≤C)
    (hforce : (∑' n, high N (conv (low N a) (low N a)) n)≤F)
    (hrec : ∀ n>N, a n≤G*conv a a n)
    (hgate : G*(F+2*C*r+r^2)≤r) :
    Summable a ∧ (∑' n,high N a n)≤r := by
  have hMass (M : ℕ) : (∑' n, window N M a n)≤r := by
    induction M with
    | zero =>
        have hzero : window N 0 a=0 := by
          funext k
          rw [window,ite_eq_right (by omega : ¬(N<k ∧ k≤0)),Pi.zero_apply]
        simpa [hzero] using hr
    | succ M ih =>
        by_cases hN : N≤M
        · let b := low N a
          let c := window N M a
          have hb : Summable b := low_summable a N
          have hc : Summable c := window_summable a N M
          have hb₀ (n : ℕ) : 0≤b n := (cut_nonneg a ha n N M).1
          have hc₀ (n : ℕ) : 0≤c n := (cut_nonneg a ha n N M).2.2
          have hbb := conv_summable hb hb hb₀ hb₀
          have hbc := conv_summable hb hc hb₀ hc₀
          have hcb := conv_summable hc hb hc₀ hb₀
          have hcc := conv_summable hc hc hc₀ hc₀
          have hbb' : Summable (high N (conv b b)) :=
            hbb.of_nonneg_of_le (fun n => (cut_nonneg _ (conv_nonneg hb₀ hb₀) n N M).2.1)
              fun n => by by_cases h : N<n <;> simp [high,h,conv_nonneg hb₀ hb₀]
          let g := fun n => G*(high N (conv b b) n+conv b c n+conv c b n+conv c c n)
          have hg : Summable g := (((hbb'.add hbc).add hcb).add hcc).mul_left G
          have hdom (n : ℕ) : window N (M+1) a n≤g n := by
            by_cases hh : N<n ∧ n≤M+1
            · rw [window,ite_eq_left hh]
              have he := (hrec n hh.1)
              rw [conv_cutoff a hN hh.2 ha0,conv_distribute] at he
              simpa only [g,high,ite_eq_left hh.1,b,c] using he
            · rw [window,ite_eq_right hh]
              apply mul_nonneg hG
              have h1 := (cut_nonneg _ (conv_nonneg hb₀ hb₀) n N M).2.1
              have h2 := conv_nonneg hb₀ hc₀ n
              have h3 := conv_nonneg hc₀ hb₀ n
              have h4 := conv_nonneg hc₀ hc₀ n
              linarith
          have htotal := (window_summable a N (M+1)).tsum_le_tsum hdom hg
          have hGsum : (∑' n,g n)=G*((∑' n,high N (conv b b) n)+
              (∑' n,b n)*(∑' n,c n)+(∑' n,c n)*(∑' n,b n)+(∑' n,c n)^2) := by
            unfold g
            rw [tsum_mul_left,((hbb'.add hbc).add hcb).tsum_add hcc,
              (hbb'.add hbc).tsum_add hcb,hbb'.tsum_add hbc,
              conv_tsum hb hc hb₀ hc₀,conv_tsum hc hb hc₀ hb₀,conv_tsum hc hc hc₀ hc₀,pow_two]
          have hbs : 0≤∑' n,b n := tsum_nonneg hb₀
          have hcs : 0≤∑' n,c n := tsum_nonneg hc₀
          rw [hGsum] at htotal
          refine htotal.trans ((mul_le_mul_of_nonneg_left ?_ hG).trans hgate)
          have h1 := mul_le_mul hlead ih hcs hC
          have h2 := mul_le_mul ih hlead hbs hr
          have h3 := pow_le_pow_left₀ hcs ih 2
          linarith only [hforce,h1,h2,h3]
        · have hzero : window N (M+1) a=0 := by
            funext k
            simp [window,show ¬(N<k ∧ k≤M+1) by omega]
          simpa [hzero] using hr
  have hpart (m : ℕ) : (∑ n ∈ range m, high N a n)≤r := by
    cases m with
    | zero => simpa using hr
    | succ M =>
      have he : (∑ n ∈ range (M+1), high N a n) = ∑' n,window N M a n := by
        rw [tsum_eq_sum (s:=range (M+1)) (f:=window N M a) (fun n hn=>by
          have hh : ¬(N<n ∧ n≤M) := by simp only [mem_range] at hn; omega
          rw [window,ite_eq_right hh])]
        apply sum_congr rfl
        intro n hn
        have hM : n≤M := by simpa only [mem_range,Nat.lt_succ_iff] using hn
        simp [high,window,hM]
      exact he.trans_le (hMass M)
  have hn : ∀ n, 0≤high N a n := fun n => (cut_nonneg a ha n N 0).2.1
  have hs := summable_of_sum_range_le hn hpart
  have he : a=low N a+high N a := by
    funext n
    by_cases h : n≤N
    · simp [low,high,h,not_lt_of_ge h]
    · simp [low,high,h,lt_of_not_ge h]
  exact ⟨he ▸ (low_summable a N).add hs,Real.tsum_le_of_sum_range_le hn hpart⟩

/-- The reciprocal-order inverse bound supplies the first Taylor moment. -/
theorem moment_majorant {a : ℕ→ℝ} {N : ℕ} {C : ℝ}
    (hC : 0≤C) (ha : ∀ n, 0≤a n) (hs : Summable a)
    (h : ∀ n>N,(n:ℝ)*a n≤C*conv a a n) :
    Summable (fun n : ℕ => (n:ℝ)*a n) := by
  have H := (conv_summable hs hs ha ha).mul_left C
  have Hj := low_summable (fun n : ℕ => (n:ℝ)*a n) N
  refine (H.add Hj).of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg n) (ha n)) (fun n => ?_)
  by_cases hn : N<n
  · simpa [low,not_le_of_gt hn] using h n hn
  · simp [low,not_lt.mp hn,mul_nonneg hC (conv_nonneg ha ha n)]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
