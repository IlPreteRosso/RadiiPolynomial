import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.ShootingNumbers

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.MatchingData

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.ExactInterval

import Mathlib.Analysis.ODE.ExistUnique

import Mathlib.Tactic.FinCases

/-! Forward Lorenz trajectories on each archived shooting node's tube. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open Set Metric
open scoped NNReal

def lorenzInterval (v : Fin 3 → QInterval) : Fin 3 → QInterval :=
  ![QInterval.mul (QInterval.point 10) (QInterval.sub (v 1) (v 0)),
    QInterval.sub (QInterval.mul (v 0) (QInterval.sub (QInterval.point 28) (v 2))) (v 1),
    QInterval.sub (QInterval.mul (v 0) (v 1)) (QInterval.mul (QInterval.point (8/3)) (v 2))]

theorem lorenzInterval_contains {v : Fin 3 → QInterval} {x : Spatial}
    (h : ∀ i, (v i).Contains (x i)) (i : Fin 3) : (lorenzInterval v i).Contains (lorenz x i) := by
  fin_cases i
  · exact QInterval.mul_contains (QInterval.point_contains 10) (QInterval.sub_contains (h 1) (h 0))
  · exact QInterval.sub_contains
      (QInterval.mul_contains (h 0) (QInterval.sub_contains (QInterval.point_contains 28) (h 2))) (h 1)
  · have h8 : (QInterval.point (8/3)).Contains (8/3 : ℝ) := by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using QInterval.point_contains (8/3)
    exact QInterval.sub_contains (QInterval.mul_contains (h 0) (h 1))
      (QInterval.mul_contains h8 (h 2))

def nodeQ (j : Fin 160) (i : Fin 3) : ℚ := (nodeEntries[(position j i).val]!:ℚ)/matrixDenom

def nodeCenter (j : Fin 160) : Spatial := fun i => nodeQ j i

def timeCapQ : ℚ := 3/200
def nodeRadiusQ : ℚ := 1/100000

def tube (j : Fin 160) (r : ℚ) : Fin 3 → QInterval :=
  fun i => QInterval.around (nodeQ j i) r

def fieldMass (j : Fin 160) (r : ℚ) : ℚ :=
  let m := fun i : Fin 3 => (lorenzInterval (tube j r) i).mag
  max 0 (max (m 0) (max (m 1) (m 2)))

def tubeRadius (j : Fin 160) : ℚ :=
  (((List.range 20).find? fun n =>
     timeCapQ * fieldMass j (n+1) + nodeRadiusQ < n+1).getD 19 : ℚ)+1

private theorem tubeGate :
    ∀ j:Fin 160, timeCapQ*fieldMass j (tubeRadius j) + nodeRadiusQ ≤ tubeRadius j ∧
      0 ≤ tubeRadius j ∧
      (∀ i : Fin 3, |nodeQ j i| + tubeRadius j ≤ 64) := by
  native_decide

private theorem mass_ge (j : Fin 160) (r : ℚ) (i : Fin 3) :
    (lorenzInterval (tube j r) i).mag ≤ fieldMass j r := by
  let m : Fin 3 → ℚ := fun i => (lorenzInterval (tube j r) i).mag
  change m i ≤ max 0 (max (m 0) (max (m 1) (m 2)))
  fin_cases i
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem lorenz_bound (j : Fin 160) {x : Spatial} (hx : x ∈ closedBall (nodeCenter j) (tubeRadius j)) :
    ‖lorenz x‖ ≤ (fieldMass j (tubeRadius j):ℝ) := by
  rw [mem_closedBall,dist_eq_norm] at hx
  have hcoord (i : Fin 3) : |x i-(nodeQ j i:ℝ)| ≤ (tubeRadius j:ℝ) := by
    have h := (norm_le_pi_norm (x-nodeCenter j) i).trans hx
    simpa only [Pi.sub_apply,nodeCenter,Real.norm_eq_abs] using h
  have hn : 0 ≤ (fieldMass j (tubeRadius j):ℝ) := by
    exact_mod_cast (le_max_left (0:ℚ) _)
  apply (pi_norm_le_iff_of_nonneg hn).mpr
  intro i
  have h := QInterval.abs_le_mag (lorenzInterval_contains (fun i => QInterval.around_contains _ _ (hcoord i)) i)
  rw [Real.norm_eq_abs]
  exact h.trans (Rat.cast_le.mpr (mass_ge j _ i))

theorem nodeTube_le (j : Fin 160) {x : Spatial} (hx : x ∈ closedBall (nodeCenter j) (tubeRadius j)) :
    ∀ i : Fin 3, |x i| ≤ 64 := by
  rw [mem_closedBall,dist_eq_norm] at hx
  intro i
  have h := (norm_le_pi_norm (x-nodeCenter j) i).trans hx
  have hm : |(nodeQ j i:ℝ)|+(tubeRadius j:ℝ) ≤ 64 := by
    exact_mod_cast (tubeGate j).2.2 i
  rw [Pi.sub_apply,Real.norm_eq_abs,nodeCenter] at h
  linarith [abs_sub_abs_le_abs_sub (x i) (nodeQ j i:ℝ)]

private theorem prodDiff {a b c d δ : ℝ}
    (hb : |b| ≤ 64) (hc : |c| ≤ 64) (hac : |a-c| ≤ δ) (hbd : |b-d| ≤ δ) :
    |a*b-c*d| ≤ 128*δ := by
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  calc
    _ ≤ |(a-c)*b| + |c*(b-d)| := abs_add_le ..
    _ = |a-c| * |b| + |c| * |b-d| := by rw [abs_mul,abs_mul]
    _ ≤ δ*64+64*δ := add_le_add
      (mul_le_mul hac hb (abs_nonneg _) ((abs_nonneg _).trans hac))
      (mul_le_mul hc hbd (abs_nonneg _) (by norm_num))
    _ = 128*δ := by ring

theorem lorenz_lipschitz_on {s : Set Spatial} (hs : ∀ x ∈ s, ∀ i, |x i|≤64) :
    LipschitzOnWith 160 lorenz s := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm,dist_eq_norm]
  have hx' := hs x hx
  have hy' := hs y hy
  have hd (i : Fin 3) : |x i-y i| ≤ ‖x-y‖ := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (x-y) i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  fin_cases i
  · change |10*(x 1-x 0)-10*(y 1-y 0)| ≤ _
    rw [show 10*(x 1-x 0)-10*(y 1-y 0)=10*((x 1-y 1)-(x 0-y 0)) by ring,abs_mul]
    norm_num only [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 10),NNReal.coe_ofNat]
    have h := abs_sub (x 1-y 1) (x 0-y 0)
    nlinarith only [h,hd 1,hd 0,norm_nonneg (x-y)]
  · change |x 0*(28-x 2)-x 1-(y 0*(28-y 2)-y 1)| ≤ _
    rw [show x 0*(28-x 2)-x 1-(y 0*(28-y 2)-y 1) =
       (28*(x 0-y 0)-(x 0*x 2-y 0*y 2))-(x 1-y 1) by ring]
    have h := (abs_sub (28*(x 0-y 0)-(x 0*x 2-y 0*y 2)) (x 1-y 1)).trans
      (add_le_add (abs_sub (28*(x 0-y 0)) (x 0*x 2-y 0*y 2)) le_rfl)
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤28)] at h
    have hp := prodDiff (hx' 2) (hy' 0) (hd 0) (hd 2)
    norm_num only [NNReal.coe_ofNat]
    linarith only [h,hp,hd 0,hd 1,norm_nonneg (x-y)]
  · change |x 0*x 1-(8/3)*x 2-(y 0*y 1-(8/3)*y 2)| ≤ _
    rw [show x 0*x 1-(8/3)*x 2-(y 0*y 1-(8/3)*y 2) =
      (x 0*x 1-y 0*y 1)-(8/3)*(x 2-y 2) by ring]
    have h := abs_sub (x 0*x 1-y 0*y 1) ((8/3)*(x 2-y 2))
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤8/3)] at h
    have hp := prodDiff (hx' 1) (hy' 0) (hd 0) (hd 1)
    norm_num only [NNReal.coe_ofNat]
    linarith only [h,hp,hd 2,norm_nonneg (x-y)]

theorem lorenz_lipschitz_tube (j : Fin 160) :
    LipschitzOnWith 160 lorenz (closedBall (nodeCenter j) (tubeRadius j)) :=
  lorenz_lipschitz_on (fun _ hx => nodeTube_le j hx)

theorem forward_in_archived_tube (j : Fin 160) (x : Spatial)
    (hx : x ∈ closedBall (nodeCenter j) (nodeRadiusQ:ℝ)) :
    ∃ u : ℝ → Spatial, u 0 = x ∧ ∀ t ∈ Icc (0:ℝ) (timeCapQ:ℝ),
      HasDerivWithinAt u (lorenz (u t)) (Icc (0:ℝ) (timeCapQ:ℝ)) t ∧
        u t ∈ closedBall (nodeCenter j) (tubeRadius j:ℝ) := by
  let t₀ : Icc (0:ℝ) (timeCapQ:ℝ) := ⟨0,le_rfl,by norm_num [timeCapQ]⟩
  let a : ℝ≥0 := ⟨tubeRadius j,by exact_mod_cast (tubeGate j).2.1⟩
  let r : ℝ≥0 := ⟨nodeRadiusQ,by norm_num [nodeRadiusQ]⟩
  let L : ℝ≥0 := ⟨fieldMass j (tubeRadius j), by
    exact_mod_cast (le_max_left (0:ℚ) _)⟩
  let f : ℝ → Spatial → Spatial := fun _ => lorenz
  have hscalar : ((L:ℝ)*(timeCapQ:ℝ)) ≤ ((a:ℝ)-r) := by
    have hq : ((timeCapQ*fieldMass j (tubeRadius j)+nodeRadiusQ:ℚ):ℝ) ≤ (tubeRadius j:ℝ) :=
      Rat.cast_le.mpr (tubeGate j).1
    push_cast at hq
    change (fieldMass j (tubeRadius j):ℝ)*(timeCapQ:ℝ) ≤ (tubeRadius j:ℝ)-(nodeRadiusQ:ℝ)
    rw [mul_comm]
    exact le_sub_iff_add_le.mpr hq
  have hf : IsPicardLindelof f t₀ (nodeCenter j) a r L 160 := by
    apply IsPicardLindelof.of_time_independent (a := a) (L := L)
      (fun _ hx' => lorenz_bound j hx') (lorenz_lipschitz_tube j)
    simpa [t₀,max_eq_left (by norm_num [timeCapQ] : (0:ℝ)≤timeCapQ)] using hscalar
  have hx' : x ∈ closedBall (nodeCenter j) (r:ℝ) := hx
  obtain ⟨u,hu⟩ := ODE.FunSpace.exists_isFixedPt_next hf hx'
  refine ⟨u.compProj,?_,fun t ht => ⟨?_,u.compProj_mem_closedBall hf.mul_max_le⟩⟩
  · change u.compProj t₀=x
    rw [ODE.FunSpace.compProj_val,←hu,ODE.FunSpace.next_apply₀]
  · apply (ODE.hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
      u.continuous_compProj.continuousOn (fun _ _ => u.compProj_mem_closedBall hf.mul_max_le)
      x ht).congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [←hu]
    rw [ODE.FunSpace.compProj_of_mem ht',ODE.FunSpace.next_apply]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
