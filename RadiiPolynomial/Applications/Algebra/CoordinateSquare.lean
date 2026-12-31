import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Splitting
import RadiiPolynomial.Core.FixedPoint
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Abel

/-!
# The square equation at the coordinate

The linearization of (x+u)² + a at the coordinate has a scalar column and
a multiple of the coordinate operator. Solving for those two components
reduces validation to a contraction on the series alone.

At unit weight when the backward coefficients tend to one half, even
the series component of a fixed bounded linear return fails to contract
on the scalar-zero slice of every positive-radius ball about zero. This
does not preclude a different norm, another center or a nonlinear return.
-/

noncomputable section

namespace RadiiPolynomial.CoordinateSquare

open WeightedBasis Recurrence Filter Topology Metric

/-- Norm and pairwise estimates on a series ball. They require only the two
operator bounds. No inverse or compatibility condition enters these estimates. -/
theorem step_bounds {w : ℕ → ℝ} [PosWeight w]
    {B : Space w →L[ℝ] Space w →L[ℝ] Space w} {Q : Space w →L[ℝ] Space w}
    {K : ℝ} (hb : ‖B‖ ≤ 1) (hq : ‖Q‖ ≤ K) (h : Space w) (r : ℝ) :
    let T := fun u => (1/2 : ℝ) • Q (h - B u u)
    (∀ u, ‖u‖ ≤ r → ‖T u‖ ≤ K * (‖h‖ + r^2) / 2) ∧
    (∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖T x - T y‖ ≤ K * r * ‖x - y‖) := by
  dsimp only
  have hk : 0 ≤ K := (norm_nonneg _).trans hq
  have bound (x y : Space w) : ‖B x y‖ ≤ ‖x‖ * ‖y‖ := by
    refine ((B x).le_of_opNorm_le ((B.le_of_opNorm_le hb x).trans ?_) y)
    rw [one_mul]
  have half (u : Space w) : ‖(1/2 : ℝ) • Q u‖ ≤ 1/2 * (K * ‖u‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    exact mul_le_mul_of_nonneg_left (Q.le_of_opNorm_le hq u) (by norm_num)
  constructor
  · intro u hu
    refine (half _).trans ?_
    have hs := (bound u u).trans (mul_self_le_mul_self (norm_nonneg _) hu)
    rw [← sq] at hs
    have hd := (norm_sub_le h (B u u)).trans (add_le_add_right hs ‖h‖)
    linarith [mul_le_mul_of_nonneg_left hd hk]
  · intro x y hx hy'
    rw [← smul_sub, ← map_sub, sub_sub_sub_cancel_left]
    refine (half _).trans ?_
    have he : B y y - B x x = B (y-x) y + B x (y-x) := by
      rw [map_sub, show (B y - B x) y = B y y - B x y from rfl, map_sub]
      abel
    rw [he, ← neg_sub x y]
    have hd := (norm_add_le _ _).trans (add_le_add
      ((bound (-(x-y)) y).trans (mul_le_mul_of_nonneg_left hy' (norm_nonneg _)))
      ((bound x (-(x-y))).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))))
    rw [norm_neg] at hd
    linarith [mul_le_mul_of_nonneg_left hd hk]

/-- Solve a + 2 B(x,u) + B(u,u) = h. For symmetric B this is the expansion of
(x+u)² + a = x² + h. Only the series correction
is restricted to the ball. The scalar is determined by the remainder. -/
theorem exists_unique {w : ℕ → ℝ} [PosWeight w] {B : Space w →L[ℝ] Space w →L[ℝ] Space w}
    {K r : ℝ} (border : HasBoundedDivision B K) (hb : ‖B‖ ≤ 1)
    (h : Space w) (hr : 0 < r) (hl : K*r < 1) (hy : K*(‖h‖+r^2) ≤ 2*r) :
    ∃ (a : ℝ) (u : Space w), ‖u‖ ≤ r ∧
      h = a • atom w 0 + (2 : ℝ) • B (atom w 1) u + B u u ∧
      ∀ (a' : ℝ) (u' : Space w), ‖u'‖ ≤ r →
        h = a' • atom w 0 + (2 : ℝ) • B (atom w 1) u' + B u' u' → u'=u ∧ a'=a := by
  obtain ⟨F, Q, _, hq, split, _⟩ := border
  let T := fun u => (1/2 : ℝ) • Q (h-B u u)
  have dual (a : ℝ) (u : Space w) :
      h = a • atom w 0 + (2 : ℝ) • B (atom w 1) u + B u u ↔
      F (h-B u u) = a ∧ T u = u := by
    rw [← sub_eq_iff_eq_add, ← map_smul (B (atom w 1)), split]
    unfold T
    have cancel (x : Space w) : (1/2 : ℝ) • x = u ↔ x = (2 : ℝ) • u := by
      constructor
      · intro he
        rw [← he, smul_smul]
        norm_num
      · intro he
        rw [he, smul_smul]
        norm_num
    rw [cancel]
  obtain ⟨image, pairs⟩ := step_bounds hb hq h r
  have hm : Set.MapsTo T (closedBall 0 r) (closedBall 0 r) := by
    intro u hu
    rw [mem_closedBall_zero_iff] at hu ⊢
    exact (image u hu).trans (by linarith)
  have lip : ∀ x ∈ closedBall (0 : Space w) r, ∀ y ∈ closedBall (0 : Space w) r,
      dist (T x) (T y) ≤ K*r * dist x y := by
    intro x hx y hy'
    rw [mem_closedBall_zero_iff] at hx hy'
    rw [dist_eq_norm, dist_eq_norm]
    exact pairs x y hx hy'
  obtain ⟨u, hu, fix, uniq⟩ := exists_fixedPoint_of_mapsTo (Set.Subset.refl _)
    isClosed_closedBall.isComplete ⟨0, mem_closedBall_self hr.le⟩ hm lip hl
  refine ⟨F (h-B u u), u, mem_closedBall_zero_iff.mp hu, (dual _ _).mpr ⟨rfl, fix⟩, ?_⟩
  intro a' u' hu' eq
  obtain ⟨ha, hf⟩ := (dual _ _).mp eq
  have eu := uniq u' (mem_closedBall_zero_iff.mpr hu') hf
  exact ⟨eu, by rw [← ha, eu]⟩

variable {w : ℕ → ℝ} [PosWeight w]

/-- A Lipschitz bound on a ball about zero bounds the operator norm of the
linear defect whenever the remaining part is even. -/
theorem norm_defect_le_of_even {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S R : V →L[ℝ] V) (G : V → V) (even : ∀ x, G (-x) = G x)
    {r k : ℝ} (hr : 0 < r) (hk : 0 ≤ k)
    (pair : ∀ x y : V, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖(x - R (S x + G x)) - (y - R (S y + G y))‖ ≤ k * ‖x - y‖) :
    ‖1 - R * S‖ ≤ k := by
  refine ContinuousLinearMap.opNorm_le_of_ball hr hk ?_
  intro x hx
  have hx' : ‖x‖ ≤ r := (mem_ball_zero_iff.mp hx).le
  have h := pair x (-x) hx' (by rwa [norm_neg])
  rw [even, map_neg, map_add, map_add, map_neg] at h
  have e : (x - (R (S x) + R (G x))) - (-x - (-R (S x) + R (G x))) =
      (2 : ℝ) • (x - R (S x)) := by rw [two_smul]; abel
  rw [e, show x - -x = (2 : ℝ) • x by rw [sub_neg_eq_add, two_smul],
    norm_smul, norm_smul] at h
  change ‖x - R (S x)‖ ≤ k * ‖x‖
  norm_num at h
  linarith

/-- At unit weight with limit one half, the linear defect has norm at least one.
A smaller bound would imply bounded coordinate division. -/
theorem one_le_defect {B : Space w →L[ℝ] Space w →L[ℝ] Space w}
    {c : ℕ → ℝ} (hB : IsProduct c B) (h0 : c 0 = 0)
    (mono : Monotone c) (hh : ∀ n, c n ≤ 1/2)
    (ht : Tendsto c atTop (𝓝 (1/2))) (hw : ∀ n, w n = 1)
    (R : Space w →L[ℝ] Space w) :
    1 ≤ ‖1 - R * B (atom w 1)‖ := by
  let S := B (atom w 1)
  by_contra! h
  obtain ⟨F, _, fu, ft, _, fm⟩ := hB.observe 0 h0 hh (fun n => (hw n).ge) (by simp)
  obtain ⟨u, hu⟩ : IsUnit (R * S) := by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h
  let J := (↑(u⁻¹) : Space w →L[ℝ] Space w) * R
  have ji : J * S = 1 := by
    dsimp only [J]
    rw [mul_assoc, ← hu]
    exact Units.inv_mul u
  let Q := J.comp (ContinuousLinearMap.id ℝ _ - F.smulRight (atom w 0))
  have eval (x) : Q x = J (x - F x • atom w 0) := rfl
  have seed : Q (atom w 0) = 0 := by rw [eval, fu, one_smul, sub_self, map_zero]
  have qi (x) : Q (S x) = x := by
    have zero : F (S x) = 0 := by unfold S; rw [fm, ft, zero_mul]
    rw [eval, zero, zero_smul, sub_zero]
    exact DFunLike.congr_fun ji x
  have hh' (n) : Q (generatorColumn c w n) = atom w n := by rw [← hB.gen]; exact qi _
  have bound := (division_geometric_iff (w := w) c h0 hh (ν := 1) le_rfl
    (fun n => by rw [hw, one_pow]) mono ht ‖Q‖ (norm_nonneg _)).mp
      ⟨Q, seed, hh', le_rfl⟩
  norm_num at bound

/-- At unit weight with limit one half, every fixed bounded linear return on the series
has Lipschitz bound at least one on any ball about zero of positive radius. -/
theorem one_le_lipschitz {B : Space w →L[ℝ] Space w →L[ℝ] Space w}
    {c : ℕ → ℝ} (hB : IsProduct c B) (h0 : c 0 = 0)
    (mono : Monotone c) (hh : ∀ n, c n ≤ 1/2)
    (ht : Tendsto c atTop (𝓝 (1/2))) (hw : ∀ n, w n = 1)
    (R : Space w →L[ℝ] Space w) (h : Space w) {r k : ℝ} (hr : 0 < r) (hk : 0 ≤ k)
    (pair : ∀ x y : Space w, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖(x - R ((2 : ℝ) • B (atom w 1) x + (B x x - h))) -
        (y - R ((2 : ℝ) • B (atom w 1) y + (B y y - h)))‖ ≤ k * ‖x - y‖) :
    1 ≤ k := by
  have m := norm_defect_le_of_even ((2 : ℝ) • B (atom w 1)) R (fun x => B x x - h)
    (fun x => by rw [map_neg, map_neg B x]; change - -(B x x) - h = _; rw [neg_neg]) hr hk pair
  rw [mul_smul_comm, ← smul_mul_assoc] at m
  exact (one_le_defect hB h0 mono hh ht hw ((2 : ℝ) • R)).trans m

end RadiiPolynomial.CoordinateSquare
