import RadiiPolynomial.Examples.Marchal.Proof.Geometry.Lobes.LobeData
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Ring.Periodic

/-! A polar-ratio criterion for the two planar lobes of the Marchal
endpoint. Each closed lobe has an injective half-open parametrization. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry

open Set

theorem reflectHeight_injective : Function.Injective reflectHeight := by
  intro p q h
  have hx := congrArg (fun r : ℝ × ℝ => r.1) h
  have hz := congrArg (fun r : ℝ × ℝ => r.2) h
  exact Prod.ext hx (neg_injective hz)

theorem increasing_polar_ratio (y z dy dz : ℝ → ℝ)
    (hy : ∀ t, HasDerivAt y (dy t) t) (hz : ∀ t, HasDerivAt z (dz t) t)
    (hpos : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), 0 < z t)
    (harea : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), y t * dz t - z t * dy t < 0) :
    StrictMonoOn (fun t => y t / z t) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro t ht
    exact ((hy t).div (hz t) (hpos t ht).ne').continuousAt.continuousWithinAt
  · intro t ht
    rw [isOpen_Ioo.interior_eq] at ht
    change 0 < deriv (y / z) t
    rw [((hy t).div (hz t) (hpos t ht).ne').deriv]
    apply div_pos
    · nlinarith only [harea t ht]
    · exact sq_pos_of_pos (hpos t ht)

/-- The signed area-rate hypothesis is required on the open first lobe,
where the height is strictly positive and the polar ratio is defined. -/
theorem two_simple_lobes (y z dy dz : ℝ → ℝ)
    (hy : ∀ t, HasDerivAt y (dy t) t) (hz : ∀ t, HasDerivAt z (dz t) t)
    (hyOdd : ∀ t, y (-t) = -y t) (hzEven : ∀ t, z (-t) = z t)
    (hyPeriod : Function.Periodic y Real.pi) (hzPeriod : Function.Antiperiodic z Real.pi)
    (hpos : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), 0 < z t)
    (harea : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), y t * dz t - z t * dy t < 0) :
    TwoSimpleLobes y z := by
  let b := Real.pi / 2
  have hπ : -b + Real.pi = b := by unfold b; ring
  have hy0 : y b = 0 := by
    have he := hyPeriod (-b)
    rw [hπ, hyOdd b] at he
    linarith
  have hz0 : z b = 0 := by
    have he := hzPeriod (-b)
    rw [hπ, hzEven b] at he
    linarith
  have hleft : planarCurve y z (-b) = (0, 0) := by
    simp [planarCurve, hyOdd b, hzEven b, hy0, hz0]
  have hmid : planarCurve y z b = (0, 0) := Prod.ext hy0 hz0
  have hShift (t : ℝ) : planarCurve y z (t + Real.pi) =
      reflectHeight (planarCurve y z t) :=
    Prod.ext (hyPeriod t) (hzPeriod t)
  have hright : planarCurve y z (b + Real.pi) = (0, 0) := by
    rw [hShift, hmid]
    simp [reflectHeight]
  have hShiftBack (t : ℝ) : planarCurve y z t =
      reflectHeight (planarCurve y z (t - Real.pi)) := by
    simpa only [sub_add_cancel] using hShift (t - Real.pi)
  have hneg (t : ℝ) (ht : t ∈ Ioo b (b + Real.pi)) : z t < 0 := by
    have he := hzPeriod (t - Real.pi)
    rw [sub_add_cancel] at he
    have hI : t - Real.pi ∈ Ioo (-b) b := ⟨by linarith [ht.1, hπ], by linarith [ht.2]⟩
    rw [he]
    exact neg_neg_of_pos (hpos _ hI)
  have hMono := increasing_polar_ratio y z dy dz hy hz hpos harea
  have hFirst : InjOn (planarCurve y z) (Ico (-b) b) := by
    intro s hs t ht h
    have hHeight : z s = z t := congrArg Prod.snd h
    by_cases hs0 : s = -b
    · by_cases ht0 : t = -b
      · exact hs0.trans ht0.symm
      · have hzS : z s = 0 := by rw [hs0, hzEven b, hz0]
        have hT : 0 < z t := hpos t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
        rw [← hHeight, hzS] at hT
        exact (lt_irrefl _ hT).elim
    · have hS := hpos s (show s ∈ Ioo (-b) b from ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩)
      by_cases ht0 : t = -b
      · rw [hHeight, ht0, hzEven b, hz0] at hS
        exact (lt_irrefl _ hS).elim
      · apply hMono.injOn
          (show s ∈ Ioo (-b) b from ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩)
          (show t ∈ Ioo (-b) b from ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩)
        exact congrArg (fun p : ℝ × ℝ => p.1 / p.2) h
  have hSecond : InjOn (planarCurve y z) (Ico b (b + Real.pi)) := by
    intro s hs t ht h
    have hs' : s - Real.pi ∈ Ico (-b) b := ⟨by linarith [hs.1, hπ], by linarith [hs.2]⟩
    have ht' : t - Real.pi ∈ Ico (-b) b := ⟨by linarith [ht.1, hπ], by linarith [ht.2]⟩
    rw [hShiftBack s, hShiftBack t] at h
    have he := hFirst hs' ht' (reflectHeight_injective h)
    linarith
  have hTrace : planarCurve y z '' secondLobe = reflectHeight '' (planarCurve y z '' firstLobe) := by
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hI : t - Real.pi ∈ firstLobe := ⟨by linarith [ht.1, hπ], by linarith [ht.2]⟩
      exact ⟨_, ⟨t - Real.pi, hI, rfl⟩, (hShiftBack t).symm⟩
    · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
      have hI : t + Real.pi ∈ secondLobe := ⟨by linarith [ht.1, hπ], by linarith [ht.2]⟩
      exact ⟨t + Real.pi, hI, hShift t⟩
  have hIntersection : planarCurve y z '' firstLobe ∩ planarCurve y z '' secondLobe = {(0, 0)} := by
    ext p
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, ⟨t, ht, h⟩⟩
      apply mem_singleton_iff.mpr
      rcases eq_or_lt_of_le hs.1 with he | hlo
      · rw [← he]
        exact hleft
      rcases eq_or_lt_of_le hs.2 with he | hhi
      · rw [he]
        exact hmid
      have hp : 0 < z s := hpos s ⟨hlo, hhi⟩
      have hzs : z t = z s := congrArg Prod.snd h
      rcases eq_or_lt_of_le ht.1 with he | hlow
      · rw [← he, hz0] at hzs
        linarith
      rcases eq_or_lt_of_le ht.2 with he | hhigh
      · rw [he] at hzs
        have hzR : z (b + Real.pi) = 0 := congrArg Prod.snd hright
        rw [hzR] at hzs
        linarith
      · linarith [hneg t ⟨hlow, hhigh⟩]
    · intro hp
      rw [mem_singleton_iff.mp hp]
      have hb₁ : b ∈ firstLobe := ⟨by have := Real.pi_pos; dsimp [b]; linarith, le_rfl⟩
      have hb₂ : b ∈ secondLobe := ⟨le_rfl, by linarith [Real.pi_pos]⟩
      exact ⟨⟨b, hb₁, hmid⟩, ⟨b, hb₂, hmid⟩⟩
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  exact ⟨hyc.prodMk hzc, hleft, hmid, hright,
    hFirst, hSecond, hpos, hneg, hTrace, hIntersection⟩

/-- Ordered determinant of the tangent at the middle crossing and the
tangent at the initial crossing. -/
theorem crossing_tangent_determinant (y z dy dz : ℝ → ℝ)
    (hy : ∀ t, HasDerivAt y (dy t) t) (hz : ∀ t, HasDerivAt z (dz t) t)
    (hyPeriod : Function.Periodic y Real.pi) (hzPeriod : Function.Antiperiodic z Real.pi) :
    dy (Real.pi / 2) * dz (-(Real.pi / 2)) -
      dz (Real.pi / 2) * dy (-(Real.pi / 2)) =
        -2 * dy (Real.pi / 2) * dz (Real.pi / 2) := by
  let b := Real.pi / 2
  change dy b * dz (-b) - dz b * dy (-b) = -2 * dy b * dz b
  have hπ : -b + Real.pi = b := by unfold b; ring
  have hShift : HasDerivAt (fun t : ℝ => t + Real.pi) 1 (-b) :=
    (hasDerivAt_id (-b)).add_const _
  have hY := (hy (-b + Real.pi)).comp (h := fun t : ℝ => t + Real.pi) (-b) hShift
  have hZ := (hz (-b + Real.pi)).comp (h := fun t : ℝ => t + Real.pi) (-b) hShift
  have hYf : (fun t : ℝ => y (t + Real.pi)) = y := funext hyPeriod
  have hZf : (fun t : ℝ => z (t + Real.pi)) = -z := funext hzPeriod
  simp only [Function.comp_def, hπ, mul_one, hYf] at hY
  simp only [Function.comp_def, hπ, mul_one, hZf] at hZ
  have hYeq : dy (-b) = dy b := (hy (-b)).unique hY
  have hZeq : -dz (-b) = dz b := (hz (-b)).neg.unique hZ
  rw [hYeq]
  linear_combination -dy b * hZeq

theorem transverse_crossing (y z dy dz : ℝ → ℝ)
    (hy : ∀ t, HasDerivAt y (dy t) t) (hz : ∀ t, HasDerivAt z (dz t) t)
    (hyPeriod : Function.Periodic y Real.pi) (hzPeriod : Function.Antiperiodic z Real.pi)
    (hyTangent : dy (Real.pi / 2) ≠ 0) (hzTangent : dz (Real.pi / 2) ≠ 0) :
    dy (Real.pi / 2) * dz (-(Real.pi / 2)) -
      dz (Real.pi / 2) * dy (-(Real.pi / 2)) ≠ 0 := by
  rw [crossing_tangent_determinant y z dy dz hy hz hyPeriod hzPeriod]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hyTangent) hzTangent

end RadiiPolynomial.Examples.Marchal.Internal.Geometry
