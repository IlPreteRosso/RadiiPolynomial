import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

def symbolGrid : ℤ := 2^96

def entryCornerOK (q p0 p2 D n aLo aHi hLo hHi : ℤ) : Bool :=
  let budget := D * min |hLo| |hHi|
  let fit := fun x y : ℤ => 200*n*|q*y - 2*(symbolGrid*p0 + x*p2)| ≤ budget
  decide ((hHi < 0 ∨ 0 < hLo) ∧ fit aLo hLo ∧ fit aLo hHi ∧ fit aHi hLo ∧ fit aHi hHi)

private theorem affine_abs_le {m b l u x R : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (hfitl : |m*l+b| ≤ R) (hfitu : |m*u+b| ≤ R) : |m*x+b| ≤ R := by
  obtain ⟨hll,hlu⟩ := abs_le.mp hfitl
  obtain ⟨hul,huu⟩ := abs_le.mp hfitu
  rcases le_total 0 m with hp | hm
  · exact abs_le.mpr ⟨hll.trans (add_le_add (mul_le_mul_of_nonneg_left hl hp) le_rfl),
      (add_le_add (mul_le_mul_of_nonneg_left hu hp) le_rfl).trans huu⟩
  · exact abs_le.mpr ⟨hul.trans (add_le_add (mul_le_mul_of_nonpos_left hu hm) le_rfl),
      (add_le_add (mul_le_mul_of_nonpos_left hl hm) le_rfl).trans hlu⟩

theorem entryCornerOK_sound (q p0 p2 D n aLo aHi hLo hHi : ℤ)
    (hcheck : entryCornerOK q p0 p2 D n aLo aHi hLo hHi = true)
    (hD : 0 < D) (hn : 0 < n) {α h : ℝ}
    (haLo : (aLo:ℝ) ≤ (symbolGrid:ℝ)*α) (haHi : (symbolGrid:ℝ)*α ≤ (aHi:ℝ))
    (hhLo : (hLo:ℝ) ≤ (symbolGrid:ℝ)*h) (hhHi : (symbolGrid:ℝ)*h ≤ (hHi:ℝ)) :
    |(q:ℝ)/D - 2*((p0:ℝ)/D + α*((p2:ℝ)/D))/h| ≤ 1/(200*(n:ℝ)) := by
  let G := (symbolGrid:ℝ)
  let m := min |(hLo:ℝ)| |(hHi:ℝ)|
  let B := (D:ℝ)*m / (200*(n:ℝ))
  let f := fun x y : ℝ => (q:ℝ)*y - 2*(G*(p0:ℝ) + x*(p2:ℝ))
  have hGp : 0 < G := by norm_num [G, symbolGrid]
  have hDp : 0 < (D:ℝ) := by exact_mod_cast hD
  have hnp : 0 < 200*(n:ℝ) := by positivity
  obtain ⟨hs,hll,hlu,hul,huu⟩ := of_decide_eq_true hcheck
  have hcast (x y : ℤ)
      (hx : 200*n*|q*y - 2*(symbolGrid*p0 + x*p2)| ≤ D*min |hLo| |hHi|) :
      |f (x:ℝ) (y:ℝ)| ≤ B := by
    apply (le_div_iff₀ hnp).mpr
    rw [mul_comm]
    simp only [f,G,m]
    exact_mod_cast hx
  have ha (y : ℝ) (hl : |f (aLo:ℝ) y| ≤ B) (hu : |f (aHi:ℝ) y| ≤ B) :
      |f (G*α) y| ≤ B := by
    have hef (x : ℝ) : f x y = (-2*(p2:ℝ))*x + ((q:ℝ)*y-2*G*(p0:ℝ)) := by
      unfold f; ring
    simp only [hef] at hl hu ⊢
    exact affine_abs_le haLo haHi hl hu
  have haL := ha (hLo:ℝ) (hcast _ _ hll) (hcast _ _ hul)
  have haH := ha (hHi:ℝ) (hcast _ _ hlu) (hcast _ _ huu)
  have hfit : |f (G*α) (G*h)| ≤ B := by
    simp only [f, sub_eq_add_neg] at haL haH ⊢
    exact affine_abs_le hhLo hhHi haL haH
  have hm : m ≤ |G*h| := by
    rcases hs with hs | hs
    · have hs' : (hHi:ℝ) < 0 := by exact_mod_cast hs
      exact (min_le_right _ _).trans (by
        rw [abs_of_neg hs', abs_of_neg (hhHi.trans_lt hs')]
        exact neg_le_neg hhHi)
    · have hs' : 0 < (hLo:ℝ) := by exact_mod_cast hs
      exact (min_le_left _ _).trans (by
        rw [abs_of_pos hs', abs_of_pos (hs'.trans_le hhLo)]
        exact hhLo)
  have hhn : h ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hhLo hhHi
    rcases hs with hs | hs
    · exact (not_lt_of_ge hhHi) (by exact_mod_cast hs)
    · exact (not_lt_of_ge hhLo) (by exact_mod_cast hs)
  have hh : 0 < (D:ℝ)*|G*h| := mul_pos hDp (abs_pos.mpr (mul_ne_zero hGp.ne' hhn))
  have hr : (q:ℝ)/D - 2*((p0:ℝ)/D + α*((p2:ℝ)/D))/h =
      f (G*α) (G*h) / ((D:ℝ)*(G*h)) := by
    unfold f
    field_simp [hGp.ne', hDp.ne', hhn]
  rw [hr, abs_div, abs_mul, abs_of_pos hDp]
  apply (div_le_iff₀ hh).mpr
  calc
    _ ≤ B := hfit
    _ ≤ (D:ℝ)*|G*h| / (200*(n:ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hDp.le) hnp.le
    _ = _ := by rw [div_eq_mul_inv, one_div]; ring

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
