import Mathlib.Topology.MetricSpace.Contracting

/-! A fixed point from a real-valued distance estimate on a complete invariant subset. -/

open Metric Set

namespace RadiiPolynomial

/-- A self-map of a nonempty complete subset has a fixed point if it contracts pairwise
distances there by a factor strictly smaller than one. -/
theorem exists_fixedPoint_of_mapsTo {X : Type*} [MetricSpace X] {T : X → X}
    {s : Set X} {q : ℝ} (hs : IsComplete s) (hne : s.Nonempty) (hmap : MapsTo T s s)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, dist (T x) (T y) ≤ q * dist x y) (hq : q < 1) :
    ∃ x ∈ s, Function.IsFixedPt T x := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hcontract : ContractingWith (Real.toNNReal q) (hmap.restrict T s s) :=
    ⟨Real.toNNReal_lt_one.mpr hq, (LipschitzOnWith.of_dist_le' hLip).mapsToRestrict hmap⟩
  obtain ⟨x, hx, hfix, _⟩ := hcontract.exists_fixedPoint' hs hmap hx₀ (edist_ne_top _ _)
  exact ⟨x, hx, hfix⟩

end RadiiPolynomial
