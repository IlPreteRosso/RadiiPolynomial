import LeanCert.Core.IntervalRat.Basic

import Mathlib.Data.Rat.Cast.Order

import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith

import Mathlib.Algebra.Order.Ring.Abs

/-! Exact rational interval evaluation. The endpoints are computable
while the relation to a real value uses ordinary order on ℝ. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting

structure QInterval where
  lo : ℚ
  hi : ℚ

namespace QInterval

def Contains (u : QInterval) (x : ℝ) : Prop := (u.lo:ℝ) ≤ x ∧ x ≤ (u.hi:ℝ)

def point (q : ℚ) : QInterval := ⟨q,q⟩
def around (q r : ℚ) : QInterval := ⟨q-r,q+r⟩
def add (a b : QInterval) : QInterval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : QInterval) : QInterval := ⟨-a.hi,-a.lo⟩
def sub (a b : QInterval) : QInterval := add a (neg b)
def mul (a b : QInterval) : QInterval :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
    max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def mag (a : QInterval) : ℚ := max (-a.lo) a.hi

theorem point_contains (q : ℚ) : (point q).Contains (q:ℝ) := ⟨le_rfl,le_rfl⟩

theorem add_contains {a b : QInterval} {x y : ℝ} (ha : a.Contains x) (hb : b.Contains y) :
    (add a b).Contains (x+y) := by
  simpa only [Contains,add,Rat.cast_add] using
    And.intro (add_le_add ha.1 hb.1) (add_le_add ha.2 hb.2)

theorem neg_contains {a : QInterval} {x : ℝ} (ha : a.Contains x) :
    (neg a).Contains (-x) := by
  simpa only [Contains,neg,Rat.cast_neg] using And.intro (neg_le_neg ha.2) (neg_le_neg ha.1)

theorem sub_contains {a b : QInterval} {x y : ℝ} (ha : a.Contains x) (hb : b.Contains y) :
    (sub a b).Contains (x-y) := by
  rw [sub_eq_add_neg]
  exact add_contains ha (neg_contains hb)

theorem mul_contains {a b : QInterval} {x y : ℝ} (ha : a.Contains x) (hb : b.Contains y) :
    (mul a b).Contains (x*y) := by
  let A : LeanCert.Core.IntervalRat := ⟨a.lo, a.hi, Rat.cast_le.mp (ha.1.trans ha.2)⟩
  let B : LeanCert.Core.IntervalRat := ⟨b.lo, b.hi, Rat.cast_le.mp (hb.1.trans hb.2)⟩
  exact LeanCert.Core.IntervalRat.mem_mul (I := A) (J := B) ha hb

theorem abs_le_mag {a : QInterval} {x : ℝ} (h : a.Contains x) : |x| ≤ (a.mag:ℝ) := by
  rw [mag,Rat.cast_max,Rat.cast_neg]
  exact abs_le.mpr ⟨neg_le.mp ((neg_le_neg h.1).trans (le_max_left _ _)),h.2.trans (le_max_right _ _)⟩

theorem around_contains (q r : ℚ) {x : ℝ} (h : |x-(q:ℝ)| ≤ (r:ℝ)) :
    (around q r).Contains x := by
  simp only [Contains,around,Rat.cast_sub,Rat.cast_add]
  exact ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩

end QInterval
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
