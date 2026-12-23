import Mathlib.Analysis.ODE.ExistUnique

/-!
# Uniqueness of a trajectory from a local Lipschitz condition along it

`eqOn_Icc_of_lipschitzOnWith_nhds` compares two trajectories of an autonomous equation on a
closed interval. The Lipschitz condition is asked near the values of one of them, and nothing is
asked about the range of the other. It serves the uniqueness statements for polynomial fields
`ChebyshevIVP.IsSolution.eqOn_of_compPoly` and `IVP.IsBallSolution.eqOn`, whose competitors
therefore need no bound.
-/

open Set Filter Topology

namespace RadiiPolynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two trajectories of `x' = f x` on `[a, b]` with the same value at `a` agree on `[a, b]`, if `f`
is Lipschitz on a neighbourhood, in the whole space, of each value `u t` with `t < b` of one of
them. Nothing is asked about where the other one, `v`, takes its values. Both are continuous on
`[a, b]` and have right derivatives on `[a, b)`. The Lipschitz condition is sufficient; it is not
necessary for uniqueness. A Lipschitz bound on a closed set that contains `u` is not enough. -/
theorem eqOn_Icc_of_lipschitzOnWith_nhds {f : E → E} {a b : ℝ} {u v : ℝ → E}
    (hf : ∀ t ∈ Ico a b, ∃ K, ∃ s ∈ 𝓝 (u t), LipschitzOnWith K f s)
    (huc : ContinuousOn u (Icc a b)) (hvc : ContinuousOn v (Icc a b))
    (hu : ∀ t ∈ Ico a b, HasDerivWithinAt u (f (u t)) (Ici t) t)
    (hv : ∀ t ∈ Ico a b, HasDerivWithinAt v (f (v t)) (Ici t) t) (h0 : u a = v a) :
    EqOn u v (Icc a b) := by
  refine IsClosed.Icc_subset_of_forall_exists_gt (s := {t | u t = v t}) ?_ h0 ?_
  · rw [inter_comm]
    exact (huc.prodMk hvc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
  · rintro x ⟨hx : u x = v x, hxI⟩ y (hy : x < y)
    obtain ⟨K, s, hs, hK⟩ := hf x hxI
    have hI : Icc a b ∈ 𝓝[≥] x :=
      mem_of_superset (Icc_mem_nhdsGE hxI.2) (Icc_subset_Icc hxI.1 le_rfl)
    have hus := ((huc x (Ico_subset_Icc_self hxI)).mono_of_mem_nhdsWithin hI) hs
    have hvs := ((hvc x (Ico_subset_Icc_self hxI)).mono_of_mem_nhdsWithin hI) (hx ▸ hs)
    obtain ⟨z, hz, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
      (inter_mem (inter_mem hI (Icc_mem_nhdsGE hy)) (inter_mem hus hvs))
    have hIz : Icc x z ⊆ Icc a b := fun t ht => (hsub ht).1.1
    have hzb := (hIz (right_mem_Icc.2 hz.le)).2
    have hJ : Ico x z ⊆ Ico a b := fun t ht => ⟨hxI.1.trans ht.1, ht.2.trans_le hzb⟩
    exact ⟨z, ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => s)
      (fun _ _ => hK) (huc.mono hIz) (fun t ht => hu t (hJ ht))
      (fun t ht => (hsub (Ico_subset_Icc_self ht)).2.1) (hvc.mono hIz) (fun t ht => hv t (hJ ht))
      (fun t ht => (hsub (Ico_subset_Icc_self ht)).2.2) hx (right_mem_Icc.2 hz.le),
      hz, (hsub (right_mem_Icc.2 hz.le)).1.2.2⟩

end RadiiPolynomial
