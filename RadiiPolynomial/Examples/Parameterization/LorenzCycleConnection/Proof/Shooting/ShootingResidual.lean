import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.ShootingNumbers

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.LocalFlow

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.WeightedShooting

/-! The actual multiple-shooting residual and its finite orbit face. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open Set Metric

theorem local_node_mem {u : Coordinates} (h : u ∈ closedBall normalCenter shootingRadius)
    (j : Fin 160) : node u j ∈ closedBall (nodeCenter j) (nodeRadiusQ:ℝ) := by
  rw [mem_closedBall,dist_eq_norm]
  have hr : (0:ℝ)≤nodeRadiusQ := by norm_num [nodeRadiusQ]
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  have hi : (position j i).val<480 := by
    change 3*j.val+i.val < 480
    omega
  have he := normalized_error_of_closedBall h (position j i)
  have hw : (rowWeight (position j i):ℝ)=1 := by simp [rowWeight,hi]
  rw [hw,one_mul] at he
  simpa only [Pi.sub_apply,node,nodeCenter,nodeQ,Real.norm_eq_abs,physicalCenterQ,ite_eq_left hi,
    show shootingRadius=(nodeRadiusQ:ℝ) by norm_num [shootingRadius,nodeRadiusQ]] using he

theorem valid_step {u : Coordinates} (h : u ∈ closedBall normalCenter shootingRadius) :
    0 < flightStep u ∧ flightStep u ≤ (timeCapQ:ℝ) := by
  have he := normalized_error_of_closedBall h duration
  have hw : (rowWeight duration:ℝ)=1/100 := by norm_num [rowWeight,duration]
  have hc : (physicalCenterQ duration:ℝ)=2369116089087878/10^15 := by
    norm_num [physicalCenterQ,duration,unstablePhase,stablePhase]
  rw [hw,hc] at he
  have hd := abs_le.mp he
  unfold flightStep
  norm_num [timeCapQ,shootingRadius] at *
  constructor <;> linarith

/-- The actual forward solution on an archived node's tube. -/
def forward (j : Fin 160) (x : Spatial) : ℝ → Spatial := by
  classical
  exact if hx : x ∈ closedBall (nodeCenter j) (nodeRadiusQ:ℝ)
    then Classical.choose (forward_in_archived_tube j x hx)
    else fun _ => x

theorem forward_spec (j : Fin 160) {x : Spatial}
    (hx : x ∈ closedBall (nodeCenter j) (nodeRadiusQ:ℝ)) :
    forward j x 0=x ∧ ∀ t ∈ Icc (0:ℝ) (timeCapQ:ℝ),
      HasDerivWithinAt (forward j x) (lorenz (forward j x t)) (Icc (0:ℝ) (timeCapQ:ℝ)) t ∧
        forward j x t ∈ closedBall (nodeCenter j) (tubeRadius j:ℝ) := by
  rw [forward,dite_eq_left hx]
  exact Classical.choose_spec (forward_in_archived_tube j x hx)

def image (u : Coordinates) (j : Fin 160) : Spatial :=
  forward j (node u j) (flightStep u)

def row (j : Fin 161) (i : Fin 3) : Index := ⟨3*j.val+i.val,by omega⟩

def rowBlock (k : Index) : Fin 161 := ⟨k.val/3,by omega⟩
def rowComponent (k : Index) : Fin 3 := ⟨k.val%3,by omega⟩

theorem rowBlock_row (j : Fin 161) (i : Fin 3) : rowBlock (row j i)=j := by
  apply Fin.ext
  simp only [rowBlock,row]
  omega

theorem rowComponent_row (j : Fin 161) (i : Fin 3) : rowComponent (row j i)=i := by
  apply Fin.ext
  simp only [rowComponent,row]
  omega

def rawRow (P Q : ℝ → Spatial) (u : Coordinates) (j : Fin 161) (i : Fin 3) : ℝ :=
  if j.val=0 then node u 0 i - P (physicalCoordinates u unstablePhase) i
  else
    let k : Fin 160 := ⟨j.val-1,by omega⟩
    if hj : j.val < 160 then node u ⟨j.val,hj⟩ i - image u k i
    else image u k i - Q (physicalCoordinates u stablePhase) i

def shooting (P Q : ℝ → Spatial) (u : Coordinates) : Coordinates :=
  fun k => rawRow P Q u (rowBlock k) (rowComponent k)

private theorem shooting_on_row (P Q : ℝ → Spatial) (u : Coordinates)
    (j : Fin 161) (i : Fin 3) : shooting P Q u (row j i)=rawRow P Q u j i := by
  rw [shooting,rowBlock_row,rowComponent_row]

/-- An actual coefficient root matches local Lorenz trajectories,
including both physical phase conditions. -/
theorem matching_of_shooting_zero (P Q : ℝ → Spatial) {u : Coordinates}
    (hu : u ∈ closedBall normalCenter shootingRadius) (hz : shooting P Q u=0) :
    ∃ γ : Fin 160 → ℝ → Spatial,
      (∀ j, γ j 0 = node u j ∧ ∀ t ∈ Icc (0:ℝ) (flightStep u),
        HasDerivWithinAt (γ j) (lorenz (γ j t)) (Icc (0:ℝ) (flightStep u)) t) ∧
      γ 0 0 = P (physicalCoordinates u unstablePhase) ∧
      (∀ j k : Fin 160, k.val=j.val+1 → γ j (flightStep u)=γ k 0) ∧
      γ 159 (flightStep u) = Q (physicalCoordinates u stablePhase) := by
  let γ := fun j => forward j (node u j)
  have hγ (j : Fin 160) := forward_spec j (local_node_mem hu j)
  have hstep := valid_step hu
  have hrow (j : Fin 161) (i : Fin 3) : rawRow P Q u j i = 0 := by
    rw [←shooting_on_row,hz,Pi.zero_apply]
  refine ⟨γ,fun j => ⟨(hγ j).1,?_⟩,?_,?_,?_⟩
  · intro t ht
    exact ((hγ j).2 t ⟨ht.1,ht.2.trans hstep.2⟩).1.mono (fun _ h => ⟨h.1,h.2.trans hstep.2⟩)
  · change forward 0 (node u 0) 0 = _
    rw [(hγ 0).1]
    funext i
    apply sub_eq_zero.mp
    simpa [rawRow] using hrow 0 i
  · intro j k hk
    change image u j = forward k (node u k) 0
    rw [(hγ k).1]
    funext i
    have hh := hrow ⟨k.val,by omega⟩ i
    have hk' : k.val≠0 := by omega
    have hp : (⟨k.val-1,by omega⟩:Fin 160)=j := by
      apply Fin.ext
      change k.val-1=j.val
      omega
    simp only [rawRow,ite_eq_right hk',dite_eq_left k.isLt,hp] at hh
    exact (sub_eq_zero.mp hh).symm
  · funext i
    apply sub_eq_zero.mp
    simpa [rawRow,image,γ] using hrow 160 i

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
