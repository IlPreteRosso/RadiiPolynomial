import RadiiPolynomial.Applications.Algebra.CoordinateSquare
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Families
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Module

/-!
# A square equation with a vanishing linear multiplier

Take 0 = c₀ ≤ c₁ ≤ … with limit one half, in two geometric norms. For x the
coordinate and h = x³/1000, solve (x+u)² + a = x² + h. At weight 2ⁿ the
constructed division by x gives a contraction on the ball of radius 1/100.
The identity on the modes takes that solution to unit weight, where no
fixed bounded linear return makes the displayed step a strict contraction
on a ball about zero of positive radius.

This example is designed to distinguish existence of a solution from
existence of a contracting step of the prescribed form. Uniqueness is in the
stronger series ball. The last theorem states the physical branch directly.
-/

noncomputable section

namespace RadiiPolynomial.Examples.CertificationRoutes.RecurrenceSquare

open WeightedBasis Recurrence Filter Topology

variable {w : ℕ → ℝ} [PosWeight w]

/-- A bounded bilinear operation on the real coefficient space. -/
abbrev ProdOp (w : ℕ → ℝ) [PosWeight w] := Space w →L[ℝ] Space w →L[ℝ] Space w

/-- The coefficient expression for t³/1000 with multiplication B. -/
def input (B : ProdOp w) : Space w := (1/1000 : ℝ) • B (atom w 1) (B (atom w 1) (atom w 1))

/-- The ordered equation a + 2 B(x,u) + B(u,u) = h and the bound on u.
For symmetric B this is the expanded square equation. -/
def Solves (B : ProdOp w) (a : ℝ) (u : Space w) : Prop :=
  ‖u‖ ≤ 1/100 ∧ input B = a • atom w 0 + (2 : ℝ) • B (atom w 1) u + B u u

private theorem norm_input_le {B : ProdOp w} (hw : w 1 = 2)
    (hb : ‖B‖ ≤ 1) : ‖input B‖ ≤ 8/1000 := by
  have h (x y : Space w) : ‖B x y‖ ≤ ‖x‖ * ‖y‖ :=
    (B x).le_of_opNorm_le (by simpa using B.le_of_opNorm_le hb x) y
  have he : ‖atom w 1‖ = 2 := (norm_atom 1).trans hw
  have h1 := h (atom w 1) (atom w 1)
  have h2 := h (atom w 1) (B (atom w 1) (atom w 1))
  rw [he] at h1 h2
  rw [input, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/1000)]
  linarith

/-- The series component of the corrected step on the slice with scalar zero. -/
def step (B : ProdOp w) (R : Space w →L[ℝ] Space w) (x : Space w) : Space w :=
  x - R ((2 : ℝ) • B (atom w 1) x + (B x x - input B))

/-- One fixed linear return satisfies the stated image and Lipschitz bounds
on the ball of radius 1/100 about zero. -/
theorem contracting_return {B : ProdOp w} (hw : w 1 = 2)
    (hb : ‖B‖ ≤ 1) (border : HasBoundedDivision B (4/3)) :
    ∃ R : Space w →L[ℝ] Space w,
      (∀ x, ‖x‖ ≤ 1/100 → ‖step B R x‖ ≤ 27/5000) ∧
      ∀ x y, ‖x‖ ≤ 1/100 → ‖y‖ ≤ 1/100 →
        ‖step B R x - step B R y‖ ≤ 1/75 * ‖x - y‖ := by
  obtain ⟨F, Q, _, hq, solve, _⟩ := border
  let R := (1/2 : ℝ) • Q
  have eq (x) : step B R x = (1/2 : ℝ) • Q (input B - B x x) := by
    have left := ((solve (B (atom w 1) x) 0 x).mp (by simp)).2
    change x - (1/2 : ℝ) • Q ((2 : ℝ) • B (atom w 1) x + (B x x - input B)) = _
    rw [map_add, map_smul, left, map_sub, map_sub]
    module
  obtain ⟨image, pairs⟩ := CoordinateSquare.step_bounds hb hq (input B) (1/100)
  refine ⟨R, ?_, ?_⟩
  · intro x hx
    rw [eq]
    exact (image x hx).trans (by linarith [norm_input_le hw hb])
  · intro x y hx hy
    rw [eq, eq, show (1/75 : ℝ) = 4/3 * (1/100) by norm_num]
    exact pairs x y hx hy

/-- Given a norm-two coordinate, bilinear norm at most one and division bound 4/3,
there is one pair,
unique among pairs with the prescribed series bound. -/
theorem certified {B : ProdOp w} (hw : w 1 = 2)
    (hb : ‖B‖ ≤ 1) (border : HasBoundedDivision B (4/3)) :
    ∃ a u, Solves B a u ∧ ∀ a' u', Solves B a' u' → u'=u ∧ a'=a := by
  have bound := norm_input_le hw hb
  obtain ⟨a, u, hu, eq, un⟩ := CoordinateSquare.exists_unique (r := 1/100) border hb (input B)
    (by norm_num) (by norm_num) (by linarith)
  exact ⟨a, u, ⟨hu, eq⟩, fun a' u' h' => un a' u' h'.1 h'.2⟩

private theorem read_solution {B : ProdOp w} {a : ℝ} {u : Space w} (h : Solves B a u)
    {t : ℝ} (F : Space w →L[ℝ] ℝ) (hF : ‖F‖ ≤ 1)
    (hu : F (atom w 0) = 1) (ht : F (atom w 1) = t) (mul : ∀ x y, F (B x y) = F x * F y) :
    |F u| ≤ 1/100 ∧ (t + F u)^2 + a = t^2 + (1/1000 : ℝ)*t^3 := by
  constructor
  · simpa using (F.le_of_opNorm_le hF u).trans (by simpa using h.1 : 1 * ‖u‖ ≤ 1/100)
  have eq := congrArg F h.2
  simp only [input, map_add, map_smul, mul, ht, hu, smul_eq_mul] at eq
  linarith

private theorem branch (u : ℝ → ℝ) (a : ℝ) (hc : ContinuousOn u (Set.Icc (-1) 1))
    (hu : ∀ t, |t| ≤ 1 → |u t| ≤ 1/100)
    (he : ∀ t, |t| ≤ 1 → (t+u t)^2+a=t^2+(1/1000 : ℝ)*t^3) :
    a=0 ∧ ∀ t, |t|≤1 → t+u t = t * Real.sqrt (1+t/1000) := by
  let f := fun t => t + u t
  have hf : ContinuousOn f (Set.Icc (-1) 1) := continuousOn_id.add hc
  have hm : f (-1) ≤ 0 := by
    unfold f
    linarith [(abs_le.mp (hu (-1) (by norm_num))).2]
  have hp : 0 ≤ f 1 := by
    unfold f
    linarith [(abs_le.mp (hu 1 (by norm_num))).1]
  have cross (x y : ℝ) (hx : -1 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y)
      (fx : f x ≤ 0) (fy : 0 ≤ f y) :
      ∃ s ∈ Set.Icc x y, f s = 0 :=
    intermediate_value_Icc hxy (hf.mono (Set.Icc_subset_Icc hx hy))
        (show (0 : ℝ) ∈ Set.Icc (f x) (f y) from ⟨fx, fy⟩)
  have zero (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hz : f s = 0) :
      a = s^2 * (1+s/1000) := by
    have h := he s (abs_le.mpr hs)
    change s + u s = 0 at hz
    rw [hz] at h
    linarith
  obtain ⟨s, hs, hs0⟩ := cross (-1) 1 le_rfl le_rfl (by norm_num) hm hp
  have ha : a = 0 := by
    have h := he 0 (by norm_num)
    have hpos : 0 ≤ s^2 * (1+s/1000) := mul_nonneg (sq_nonneg _) (by linarith [hs.1])
    linarith [zero s hs hs0, sq_nonneg (0 + u 0)]
  have only (z : ℝ) (hz : z ∈ Set.Icc (-1 : ℝ) 1) (hz0 : f z = 0) : z = 0 := by
    by_contra h
    have hpos := mul_pos (sq_pos_of_ne_zero h) (show 0 < 1+z/1000 by linarith [hz.1])
    linarith [zero z hz hz0]
  refine ⟨ha, ?_⟩
  intro t ht
  obtain ⟨hl, hr⟩ := abs_le.mp ht
  have hpos : 0 ≤ 1+t/1000 := by linarith
  have eq : (f t)^2 = (t * Real.sqrt (1+t/1000))^2 := by
    rw [mul_pow, Real.sq_sqrt hpos]
    unfold f
    linarith [he t ht]
  change f t = _
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h | h
  · exact h
  rcases lt_trichotomy t 0 with hlt | heq | hgt
  · have hft : 0 ≤ f t := by
      rw [h]
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hlt.le (Real.sqrt_nonneg _))
    obtain ⟨z, hz, hz0⟩ := cross (-1) t le_rfl hr hl hm hft
    have hz' := only z ⟨hz.1, hz.2.trans hr⟩ hz0
    linarith [hz.2]
  · simpa [heq] using h
  · have hft : f t ≤ 0 := by
      rw [h]
      exact neg_nonpos.mpr (mul_nonneg hgt.le (Real.sqrt_nonneg _))
    obtain ⟨z, hz, hz0⟩ := cross t 1 hl le_rfl hr hft hp
    have hz' := only z ⟨hl.trans hz.1, hz.2⟩ hz0
    linarith [hz.1]

variable {w v : ℕ → ℝ} [PosWeight w] [PosWeight v]

/-- At weights at least one every solution in the given ball has scalar zero.
Each real interval evaluation gives the same signed square root. -/
theorem physical {B : ProdOp w} {c : ℕ → ℝ} (hB : IsProduct c B) (h0 : c 0 = 0)
    (hh : ∀ n, c n ≤ 1/2) (hw : ∀ n, 1 ≤ w n) {a : ℝ} {u : Space w} (hu : Solves B a u) :
    a = 0 ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ F : Space w →L[ℝ] ℝ,
      (∀ n, F (atom w n) = mode c t n) → t + F u = t * Real.sqrt (1 + t/1000) := by
  have hx := fun (t : ℝ) (ht : |t| ≤ 1) => hB.observe t h0 hh hw ht
  choose! F hf using hx
  have hr (t) (ht : |t| ≤ 1) := read_solution hu (F t) (hf t ht).1 (hf t ht).2.1
    (hf t ht).2.2.1 (hf t ht).2.2.2.2
  have hc := continuousOn_of_mode c F (fun t ht => (hf t ht).1) (fun t ht => (hf t ht).2.2.2.1) u
  obtain ⟨ha, he⟩ := branch (fun t => F t u) a hc (fun t ht => (hr t ht).1)
    (fun t ht => (hr t ht).2)
  refine ⟨ha, ?_⟩
  intro t ht G hG
  have eq : G = F t := by
    apply ContinuousLinearMap.ext_on dense_span_atom
    rintro _ ⟨n, rfl⟩
    rw [hG, (hf t ht).2.2.2.1]
  rw [eq]
  exact he t ht

private theorem carries {B : ProdOp w} {D : ProdOp v} {u : Space w} {a : ℝ}
    (F : Space w →L[ℝ] Space v) (hf : ‖F‖ ≤ 1) (hatom : ∀ n, F (atom w n) = atom v n)
    (mul : ∀ x y, F (B x y) = D (F x) (F y)) (hs : Solves B a u) :
    Solves D a (F u) := by
  have h := congrArg F hs.2
  simp only [input, map_add, map_smul, mul, hatom] at h
  exact ⟨(F.le_of_opNorm_le hf _).trans (by rw [one_mul]; exact hs.1), h⟩

/-- For 0 = c₀ ≤ c₁ ≤ … tending to one half, weight 2ⁿ supplies a contraction on the
ball of radius 1/100. The same equation has a solution in the unit
weight, where no fixed bounded linear return gives a strict contraction on any ball
of positive radius about zero. -/
theorem contrast (c : ℕ → ℝ) (h0 : c 0 = 0) (mono : Monotone c)
    (hh : ∀ n, c n ≤ 1/2) (ht : Tendsto c atTop (𝓝 (1/2)))
    (hw : ∀ n, w n = 2^n) (hv : ∀ n, v n = 1) :
    ∃ (B : ProdOp w) (D : ProdOp v) (F : Space w →L[ℝ] Space v) (u : Space w),
      IsProduct c B ∧ IsProduct c D ∧ ‖F‖ ≤ 1 ∧ (∀ n, F (atom w n) = atom v n) ∧
      (∀ x y, F (B x y) = D (F x) (F y)) ∧
      Solves B 0 u ∧ (∀ a y, Solves B a y → y=u ∧ a=0) ∧ Solves D 0 (F u) ∧
      (∀ t : ℝ, |t| ≤ 1 → ∃ G : Space v →L[ℝ] ℝ,
        (∀ n, G (atom v n) = mode c t n) ∧ t + G (F u) = t * Real.sqrt (1 + t/1000)) ∧
      (∃ R : Space w →L[ℝ] Space w,
        (∀ x, ‖x‖ ≤ 1/100 → ‖step B R x‖ ≤ 27/5000) ∧
        ∀ x y, ‖x‖ ≤ 1/100 → ‖y‖ ≤ 1/100 →
          ‖step B R x - step B R y‖ ≤ 1/75 * ‖x - y‖) ∧
      ∀ (R : Space v →L[ℝ] Space v) (r k : ℝ), 0 < r → 0 ≤ k →
        (∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
          ‖step D R x - step D R y‖ ≤ k * ‖x - y‖) → 1 ≤ k := by
  obtain ⟨B, hB, _, nb⟩ := geometric_product c h0 mono hh (ν := 2) (by norm_num) hw
  obtain ⟨D, hD, _, _⟩ := geometric_product (w := v) c h0 mono hh (ν := 1) le_rfl
    (fun n => by rw [hv, one_pow])
  have hw1 (n) : 1 ≤ w n := by rw [hw]; exact one_le_pow₀ (by norm_num)
  obtain ⟨F, hf, hatom, mul⟩ :=
    hB.reweight (fun n => by linarith [hh n]) hD (fun n => (hv n).trans_le (hw1 n))
  have hb := (hB.hasBoundedDivision_iff h0 mono hh ht (ν := 2) (by norm_num) hw
    (K := 4/3) (by norm_num)).mpr (by norm_num)
  obtain ⟨a, u, sol, un⟩ := certified (by rw [hw, pow_one]) nb hb
  have ha := (physical hB h0 hh hw1 sol).1
  subst a
  have hu := carries F hf hatom mul sol
  refine ⟨B, D, F, u, hB, hD, hf, hatom, mul, sol, un, hu, ?_,
    contracting_return (by rw [hw, pow_one]) nb hb, ?_⟩
  · intro t h
    obtain ⟨G, _, _, _, hg, _⟩ := hD.observe t h0 hh (fun n => (hv n).ge) h
    exact ⟨G, hg, (physical hD h0 hh (fun n => (hv n).ge) hu).2 t h G hg⟩
  · intro R r k hr hk
    exact CoordinateSquare.one_le_lipschitz hD h0 mono hh ht hv R (input D) hr hk

/-- A single small correction series solves the square equation on the whole interval
and selects the branch that changes sign at zero. -/
theorem interval_branch {d : ℝ} (hd : 0 ≤ d) :
    ∃ (a : ℝ) (u : ℕ → ℝ), a = 0 ∧
      (∃ m : ℝ, HasSum (fun n : ℕ => |u n| * (2 : ℝ)^n) m ∧ m ≤ 1/100) ∧
      ∀ t : ℝ, |t| ≤ 1 → ∃ z : ℝ,
        HasSum (fun n : ℕ => u n * mode (ultraspherical d) t n) z ∧
        (t + z)^2 + a = t^2 + (1/1000 : ℝ)*t^3 ∧
        t + z = t * Real.sqrt (1 + t/1000) := by
  let w (n : ℕ) := (2 : ℝ)^n
  let v (_ : ℕ) := (1 : ℝ)
  let _ : PosWeight w := ⟨fun n => by unfold w; positivity⟩
  let _ : PosWeight v := ⟨fun _ => zero_lt_one⟩
  obtain ⟨_, _, F, u, _, _, _, hatom, _, hu, _, _, values, _⟩ :=
    contrast (w := w) (v := v) _ (ultraspherical_zero d) (ultraspherical_monotone hd)
      (ultraspherical_le_half hd) (tendsto_ultraspherical d) (fun _ => rfl) (fun _ => rfl)
  refine ⟨0, lpOneAlg.toRealSeq u, rfl, ⟨‖u‖, hasSum_abs_coeff u, hu.1⟩, ?_⟩
  intro t ht
  obtain ⟨G, hg, eq⟩ := values t ht
  have modes (n) : G.comp F (atom w n) = mode (ultraspherical d) t n := by
    rw [ContinuousLinearMap.comp_apply, hatom, hg]
  refine ⟨G (F u), hasSum_of_mode _ _ _ modes u, ?_, eq⟩
  rw [eq, mul_pow, Real.sq_sqrt (by linarith [(abs_le.mp ht).1] : 0 ≤ 1 + t/1000)]
  ring

end RadiiPolynomial.Examples.CertificationRoutes.RecurrenceSquare
