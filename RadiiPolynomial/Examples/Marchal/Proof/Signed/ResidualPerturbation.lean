import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic

/-! Source row perturbation estimates. The stage inputs are the time
derivatives and the delayed differences, before any finite return. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.ResidualPerturbation

variable {R : Type*} [NormedCommRing R]

structure PairBound (x y : R) (d M N : ℝ) : Prop where
  left : ‖x‖ ≤ M
  right : ‖y‖ ≤ M
  diff : ‖x-y‖ ≤ N*d

theorem PairBound.add {x X y Y : R} {d M N P Q : ℝ}
    (hx : PairBound x X d M N) (hy : PairBound y Y d P Q) :
    PairBound (x+y) (X+Y) d (M+P) (N+Q) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add hx.left hy.left),
    (norm_add_le _ _).trans (add_le_add hx.right hy.right), ?_⟩
  rw [show x+y-(X+Y) = (x-X)+(y-Y) by ring, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hx.diff hy.diff)

theorem PairBound.neg {x X : R} {d M N : ℝ} (hx : PairBound x X d M N) :
    PairBound (-x) (-X) d M N := by
  refine ⟨by simpa using hx.left, by simpa using hx.right, ?_⟩
  rw [show -x - -X = -(x-X) by ring, norm_neg]
  exact hx.diff

theorem PairBound.mul {x X y Y : R} {d M N P Q : ℝ}
    (hx : PairBound x X d M N) (hy : PairBound y Y d P Q) :
    PairBound (x*y) (X*Y) d (M*P) (N*P+M*Q) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hx.left
  have hN : 0 ≤ N*d := (norm_nonneg _).trans hx.diff
  refine ⟨(norm_mul_le _ _).trans
       (mul_le_mul hx.left hy.left (norm_nonneg _) hM),
      (norm_mul_le _ _).trans (mul_le_mul hx.right hy.right (norm_nonneg _) hM), ?_⟩
  rw [show x*y-X*Y = (x-X)*y + X*(y-Y) by ring]
  calc
    _ ≤ ‖(x-X)*y‖+‖X*(y-Y)‖ := norm_add_le _ _
    _ ≤ ‖x-X‖*‖y‖+‖X‖*‖y-Y‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ (N*d)*P+M*(Q*d) := add_le_add
      (mul_le_mul hx.diff hy.left (norm_nonneg _) hN)
      (mul_le_mul hx.right hy.diff (norm_nonneg _) hM)
    _ = _ := by ring

private theorem same {x : R} {d C : ℝ} (h : ‖x‖ ≤ C) : PairBound x x d C 0 :=
  ⟨h,h,by simp⟩

private theorem square {x X : R} {d M N : ℝ} (h : PairBound x X d M N) :
    PairBound (x^2) (X^2) d (M*M) (N*M+M*N) := by
  simpa only [pow_two] using h.mul h

private theorem cube {x X : R} {d : ℝ} (h : PairBound x X d 3 1) :
    PairBound (x^3) (X^3) d 27 27 := by
  convert (h.mul h).mul h using 1 <;> norm_num <;> ring

theorem force_budget {d : ℝ} {w W s S u U v V θ a A x X y Y z Z : R}
    (ht : ‖θ‖ ≤ 1)
    (hw : PairBound w W d 3 1) (hs : PairBound s S d 3 1)
    (hu : PairBound u U d 6 2) (hv : PairBound v V d 6 2)
    (ha : PairBound a A d 3 1) (hx : PairBound x X d 3 1)
    (hy : PairBound y Y d 3 1) (hz : PairBound z Z d 210 70) :
    PairBound (a-θ^2*x+(θ*y+θ*y)+((w^3*u+s^3*v)+z))
      (A-θ^2*X+(θ*Y+θ*Y)+((W^3*U+S^3*V)+Z)) d 546 506 := by
  have hθ := same (d := d) ht
  have hl := (hθ.mul hy).add (hθ.mul hy)
  have hg := ((cube hw).mul hu).add ((cube hs).mul hv)
  have h := ((ha.add (((square hθ).mul hx).neg)).add hl).add (hg.add hz)
  convert h using 1 <;> norm_num <;> ring

theorem kinematics_budget {d : ℝ} {u U v V : R}
    (hu : PairBound u U d 210 70) (hv : PairBound v V d 3 1) :
    PairBound (u-v) (U-V) d 213 71 := by
  convert hu.add hv.neg using 1 <;> norm_num <;> ring

theorem distance_budget {d : ℝ} {a A w W u U v V x X y Y z Z h H m M b B : R}
    (ha : PairBound a A d 3 1) (hw : PairBound w W d 3 1)
    (hu : PairBound u U d 6 2) (hv : PairBound v V d 6 2)
    (hx : PairBound x X d 6 2) (hy : PairBound y Y d 6 2)
    (hz : PairBound z Z d 6 2) (hh : PairBound h H d 6 2)
    (hm : PairBound m M d 210 70) (hb : PairBound b B d 3 1) :
    PairBound (w^3*(u*v+x*y+a*(z*h))+m+b) (W^3*(U*V+X*Y+A*(Z*H))+M+B)
      d 5073 9143 := by
  have hp := ((hu.mul hv).add (hx.mul hy)).add (ha.mul (hz.mul hh))
  have h := (((cube hw).mul hp).add hm).add hb
  convert h using 1 <;> norm_num

theorem restored_numeric_bound :
    (7861188/10^15 : ℝ) + 30*14000*(31/10^16) + 9000*(2/10^17) < 1/10^8 := by
  norm_num

/-- Transfer the finite signed coefficient bound along the checked error
budgets when the two preconditioned maps have been realized. -/
theorem restore_Y {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A B : E →L[ℂ] F) (u v : E)
    (hA : ‖A‖ ≤ 30) (hDiff : ‖A-B‖ ≤ 2/10^17)
    (huv : ‖u-v‖ ≤ 14000*(31/10^16)) (hv : ‖v‖ ≤ 9000)
    (hFin : ‖B v‖ ≤ 7861188/10^15) : ‖A u‖ < 1/10^8 := by
  have he : A u = B v + A (u-v) + (A-B) v := by simp; abel
  rw [he]
  have h₁ := (A.le_of_opNorm_le hA (u-v)).trans
    (mul_le_mul_of_nonneg_left huv (by norm_num))
  have h₂ := ((A-B).le_of_opNorm_le hDiff v).trans
    (mul_le_mul_of_nonneg_left hv (by norm_num))
  have hn := (norm_add_le (B v + A (u-v)) ((A-B) v)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  exact (hn.trans (add_le_add (add_le_add hFin h₁) h₂)).trans_lt
    (by convert restored_numeric_bound using 1; ring)

end RadiiPolynomial.Examples.Marchal.Internal.ResidualPerturbation
