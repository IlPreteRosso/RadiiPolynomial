import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith

/-! Contraction on a complete invariant subset, with comparison on a possibly larger region. -/

open Metric Set

namespace RadiiPolynomial

variable {X : Type*} [MetricSpace X] {T : X → X} {s U : Set X}
variable {c x y : X} {q Y b : ℝ}

/-- Comparing two fixed points uses only their pairwise distance bound. -/
theorem eq_of_fixedPoints_of_dist_le (hx : T x = x) (hy : T y = y)
    (h : dist (T x) (T y) ≤ q * dist x y) (hq : q < 1) : x = y := by
  rw [hx, hy] at h
  by_contra hne
  exact (not_lt_of_ge h) (mul_lt_of_lt_one_left (dist_pos.mpr hne) hq)

/-- The proof of existence uses a complete invariant set `s`. Uniqueness only uses the
distance bound on `U`, which can strictly contain `s`. -/
theorem exists_fixedPoint_of_mapsTo (hsU : s ⊆ U) (hs : IsComplete s) (hne : s.Nonempty)
    (hmap : MapsTo T s s)
    (hLip : ∀ x ∈ U, ∀ y ∈ U, dist (T x) (T y) ≤ q * dist x y) (hq : q < 1) :
    ∃ x ∈ s, T x = x ∧ ∀ y ∈ U, T y = y → y = x := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hlip : LipschitzOnWith (Real.toNNReal q) T s :=
    LipschitzOnWith.of_dist_le' fun x hx y hy => hLip x (hsU hx) y (hsU hy)
  have hcontract : ContractingWith (Real.toNNReal q) (hmap.restrict T s s) :=
    ⟨Real.toNNReal_lt_one.mpr hq, hlip.mapsToRestrict hmap⟩
  obtain ⟨x, hx, hfix, _⟩ := hcontract.exists_fixedPoint' hs hmap hx₀ (edist_ne_top _ _)
  exact ⟨x, hx, hfix.eq, fun y hy hyfix =>
    eq_of_fixedPoints_of_dist_le hyfix hfix.eq (hLip y hy x (hsU hx)) hq⟩

/-- To validate a raw predicate, detect it on the invariant set and send its competitors
to fixed points on the comparison region. Neither implication needs to hold outside its set. -/
theorem exists_solution_of_mapsTo {P : X → Prop}
    (hsU : s ⊆ U) (hs : IsComplete s) (hne : s.Nonempty) (hmap : MapsTo T s s)
    (hLip : ∀ x ∈ U, ∀ y ∈ U, dist (T x) (T y) ≤ q * dist x y) (hq : q < 1)
    (detect : ∀ x ∈ s, T x = x → P x) (returns : ∀ y ∈ U, P y → T y = y) :
    ∃ x ∈ s, P x ∧ ∀ y ∈ U, P y → y = x := by
  obtain ⟨x, hx, hfix, hu⟩ := exists_fixedPoint_of_mapsTo hsU hs hne hmap hLip hq
  exact ⟨x, hx, detect x hx hfix, fun y hy hPy => hu y hy (returns y hy hPy)⟩

/-- A centre defect plus an independent bound on displacement from its image
gives a closed ball containing the image. -/
theorem mapsTo_closedBall_of_center_bound (hY : dist (T c) c ≤ Y)
    (hdisplacement : ∀ x ∈ s, dist (T x) (T c) ≤ b) :
    MapsTo T s (closedBall c (Y + b)) :=
  fun x hx => mem_closedBall.mpr <|
    calc
      dist (T x) c ≤ dist (T x) (T c) + dist (T c) c := dist_triangle (T x) (T c) c
      _ ≤ b + Y := add_le_add (hdisplacement x hx) hY
      _ = Y + b := add_comm _ _

/-- Separate the estimated image radius `Y+b` from the comparison radius `r`.
The selected solution lies in the image ball, and competitors need only lie in
the larger ball. Strict `Y+b<r` is needed only for open-ball location. -/
theorem exists_solution_of_closedBall {P : X → Prop} {r : ℝ} [CompleteSpace X]
    (hr : 0 ≤ r) (hY : dist (T c) c ≤ Y)
    (hdisp : ∀ x ∈ closedBall c r, dist (T x) (T c) ≤ b) (hinv : Y + b ≤ r)
    (hLip : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, dist (T x) (T y) ≤ q * dist x y)
    (hq : q < 1)
    (detect : ∀ x ∈ closedBall c (Y + b), T x = x → P x)
    (returns : ∀ y ∈ closedBall c r, P y → T y = y) :
    ∃ x ∈ closedBall c (Y + b), P x ∧ ∀ y ∈ closedBall c r, P y → y = x := by
  have himage := mapsTo_closedBall_of_center_bound hY hdisp
  have hsub := closedBall_subset_closedBall (x := c) hinv
  have hsmall : 0 ≤ Y + b :=
    dist_nonneg.trans (mem_closedBall.mp (himage (mem_closedBall_self hr)))
  exact exists_solution_of_mapsTo hsub isClosed_closedBall.isComplete
    ⟨c, mem_closedBall_self hsmall⟩ (fun _ hx => himage (hsub hx)) hLip hq detect returns

/-- A uniform secant bound also prices the displacement from the centre. -/
theorem exists_solution_of_ball_contraction {P : X → Prop} {r : ℝ} [CompleteSpace X]
    (hr : 0 ≤ r) (hq₀ : 0 ≤ q) (hY : dist (T c) c ≤ Y) (hinv : Y + q * r ≤ r)
    (hLip : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, dist (T x) (T y) ≤ q * dist x y)
    (hq : q < 1)
    (detect : ∀ x ∈ closedBall c (Y + q * r), T x = x → P x)
    (returns : ∀ y ∈ closedBall c r, P y → T y = y) :
    ∃ x ∈ closedBall c (Y + q * r), P x ∧ ∀ y ∈ closedBall c r, P y → y = x :=
  exists_solution_of_closedBall hr hY
    (fun x hx => (hLip x hx c (mem_closedBall_self hr)).trans (mul_le_mul_of_nonneg_left hx hq₀))
    hinv hLip hq detect returns

/-- A fixed point already located in the comparison region can be enclosed using
only the centre defect and its comparison with the centre. -/
theorem dist_center_le_of_fixedPoint (hx : T x = x) (hY : dist (T c) c ≤ Y)
    (hxc : dist (T x) (T c) ≤ q * dist x c) (hq : q < 1) :
    dist x c ≤ Y / (1 - q) := by
  rw [hx] at hxc
  have h := (dist_triangle x (T c) c).trans (add_le_add hxc hY)
  apply (le_div_iff₀ (sub_pos.mpr hq)).2
  linarith [mul_comm (dist x c) q]

end RadiiPolynomial
