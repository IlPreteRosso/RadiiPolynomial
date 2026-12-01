import Mathlib.Analysis.Calculus.Deriv.MeanValue

import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Exact coordinate secants from the mean value theorem on an
enclosing interval, including coincident endpoints. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open Set

private theorem secant_ordered (f f' : ℝ→ℝ) {L R a b : ℝ}
    (hd : ∀ t ∈ Icc L R, HasDerivWithinAt f (f' t) (Icc L R) t)
    (ha : a∈Icc L R) (hb : b∈Icc L R) (hab : a<b) :
    ∃ t∈Ioo a b, f b-f a=f' t*(b-a) := by
  have hI : Icc a b ⊆ Icc L R := Icc_subset_Icc ha.1 hb.2
  have hc : ContinuousOn f (Icc a b) := by
    intro t ht
    exact (hd t (hI ht)).continuousWithinAt.mono hI
  have hD (t : ℝ) (ht : t∈Ioo a b) : HasDerivAt f (f' t) t :=
    (hd t (hI (Ioo_subset_Icc_self ht))).hasDerivAt (Icc_mem_nhds (ha.1.trans_lt ht.1) (ht.2.trans_le hb.2))
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope f f' hab hc hD
  exact ⟨t,ht,((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp h).symm⟩

theorem scalar_secant (f f' : ℝ→ℝ) {L R a b : ℝ}
    (hd : ∀ t ∈ Icc L R, HasDerivWithinAt f (f' t) (Icc L R) t)
    (ha : a∈Icc L R) (hb : b∈Icc L R) :
    ∃ t ∈ Icc (min a b) (max a b), f a-f b=f' t*(a-b) := by
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨t,ht,he⟩ := secant_ordered f f' hd ha hb h
    refine ⟨t,?_ ,?_⟩
    · simpa only [min_eq_left h.le,max_eq_right h.le] using Ioo_subset_Icc_self ht
    · linear_combination -he
  · subst b
    refine ⟨a,by simp,by simp⟩
  · obtain ⟨t,ht,he⟩ := secant_ordered f f' hd hb ha h
    refine ⟨t,?_ ,he⟩
    simpa only [min_eq_right h.le,max_eq_left h.le] using Ioo_subset_Icc_self ht

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
