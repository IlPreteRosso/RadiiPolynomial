import RadiiPolynomial.Analysis.SequenceSpace.Fourier.Realization

/-! Uniform real-part lower bound from a finite bilateral Fourier row. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Fourier
open Complex (I)
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

theorem realization_lower_of_finite_modes (K : ℕ) (c : ℤ→ℂ)
    (hSupport : ∀ k, K<k.natAbs → c k=0)
    (hSym : ∀ k, ‖c (-k)‖=‖c k‖) (t : ℝ) :
    (c 0).re-2*(∑ k ∈ Finset.Icc (1:ℤ) (K:ℤ), ‖c k‖) ≤ (realization c t).re := by
  let P : Finset ℤ := Finset.Icc 1 (K:ℤ)
  let e : ℤ↪ℤ := ⟨Neg.neg,neg_injective⟩
  let M := P.map e
  have hUnion : Finset.Icc (-(K:ℤ)) (K:ℤ)=insert 0 (P∪M) := by
    ext k
    simp only [Finset.mem_Icc,Finset.mem_insert,Finset.mem_union]
    constructor
    · intro h
      by_cases h0 : k=0
      · exact Or.inl h0
      right
      by_cases hP : 0<k
      · exact Or.inl (Finset.mem_Icc.mpr ⟨by omega,h.2⟩)
      · right
        exact Finset.mem_map.mpr ⟨-k,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,neg_neg _⟩
    · rintro (rfl|h|h)
      · omega
      · have hh := Finset.mem_Icc.mp h
        omega
      · obtain ⟨n,hn,he⟩ := Finset.mem_map.mp h
        have hh := Finset.mem_Icc.mp hn
        change -n=k at he
        omega
  have hDisj : Disjoint P M := by
    apply Finset.disjoint_left.mpr
    intro k hk hn
    obtain ⟨n,hn,he⟩ := Finset.mem_map.mp hn
    have hl := Finset.mem_Icc.mp hk
    have hr := Finset.mem_Icc.mp hn
    change -n=k at he
    omega
  have hZero : (0:ℤ)∉P∪M := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · have hh := Finset.mem_Icc.mp h
      omega
    · obtain ⟨n,hn,he⟩ := Finset.mem_map.mp h
      have hh := Finset.mem_Icc.mp hn
      change -n=0 at he
      omega
  let v : ℤ→ℂ := fun k => c k*Complex.exp (k*t*I)
  have hFinite : realization c t=∑ k ∈ Finset.Icc (-(K:ℤ)) (K:ℤ), v k := by
    unfold realization
    apply tsum_eq_sum
    intro k hk
    have hnot : ¬(-(K:ℤ)≤k ∧ k≤(K:ℤ)) := fun h => hk (Finset.mem_Icc.mpr h)
    have hzero := hSupport k (by omega)
    simp [hzero]
  have hV0 : v 0=c 0 := by simp [v]
  rw [hUnion,Finset.sum_insert hZero,Finset.sum_union hDisj,hV0,Finset.sum_map] at hFinite
  have hPos : ‖∑ k ∈ P,v k‖≤∑ k ∈ P,‖c k‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    change ‖c k*Complex.exp ((k:ℂ)*(t:ℂ)*I)‖≤‖c k‖
    rw [norm_mul,norm_exp_mul_I,mul_one]
  have hNeg : ‖∑ k ∈ P,v (e k)‖≤∑ k ∈ P,‖c k‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    change ‖c (-k)*Complex.exp (((-k:ℤ):ℂ)*(t:ℂ)*I)‖≤‖c k‖
    rw [norm_mul,norm_exp_mul_I,mul_one,hSym]
  have hRest : ‖realization c t-c 0‖≤2*(∑ k ∈ P,‖c k‖) := by
    rw [hFinite,show ∀ a b c : ℂ, a+(b+c)-a=b+c by intros; abel]
    exact (norm_add_le _ _).trans ((add_le_add hPos hNeg).trans_eq (by ring))
  have ha := (Complex.abs_re_le_norm (realization c t-c 0)).trans hRest
  rw [Complex.sub_re] at ha
  have hh := (abs_le.mp ha).1
  change (c 0).re-2*(∑ k ∈ P,‖c k‖) ≤ _
  linarith

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
