import RadiiPolynomial.Examples.Marchal.Proof.Center.RawRealization

/-! Evaluate an existing residual model after selecting its finite row,
without unfolding the closed polynomial coefficients. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual

noncomputable section
set_option maxRecDepth 4096

theorem value_transport_rev {r s : Rect} (h : r=s) (m : Model s) :
    (Eq.mpr (congrArg Model h) m).value=m.value := by
  cases h
  rfl

theorem rawM_first (j : Fin 10) (hl : j.val<3) (hz : j=0) :
    (rawM j).value=firstM.value := by
  unfold rawM
  have h₁ : Nat.decLt j.val 3 = isTrue hl := Subsingleton.elim _ _
  have h₂ : instDecidableEqFin 10 j 0 = isTrue hz := Subsingleton.elim _ _
  simp only [h₁,h₂,id]
  let a := if j=0 then firstAnchor else if j=1 then meanAnchor else gammaAnchor
  have e₁ : raw j=a := by unfold raw; exact ite_eq_left hl
  have e₂ : a=firstAnchor := ite_eq_left hz
  change (Eq.mpr (congrArg Model e₁) (Eq.mpr (congrArg Model e₂) firstM)).value = _
  rw [value_transport_rev e₁,value_transport_rev e₂]

theorem rawM_mean (j : Fin 10) (hl : j.val<3) (hz : j≠0) (ho : j=1) :
    (rawM j).value=meanM.value := by
  unfold rawM
  have h₁ : Nat.decLt j.val 3 = isTrue hl := Subsingleton.elim _ _
  have h₂ : instDecidableEqFin 10 j 0 = isFalse hz := Subsingleton.elim _ _
  have h₃ : instDecidableEqFin 10 j 1 = isTrue ho := Subsingleton.elim _ _
  simp only [h₁,h₂,h₃,id]
  let t := if j=1 then meanAnchor else gammaAnchor
  let a := if j=0 then firstAnchor else t
  have e₁ : raw j=a := by unfold raw; exact ite_eq_left hl
  have e₂ : a=t := ite_eq_right hz
  have e₃ : t=meanAnchor := ite_eq_left ho
  change (Eq.mpr (congrArg Model e₁)
    (Eq.mpr (congrArg Model e₂) (Eq.mpr (congrArg Model e₃) meanM))).value = _
  rw [value_transport_rev e₁,value_transport_rev e₂,value_transport_rev e₃]

theorem rawM_gamma (j : Fin 10) (hl : j.val<3) (hz : j≠0) (ho : j≠1) :
    (rawM j).value=gammaM.value := by
  unfold rawM
  have h₁ : Nat.decLt j.val 3 = isTrue hl := Subsingleton.elim _ _
  have h₂ : instDecidableEqFin 10 j 0 = isFalse hz := Subsingleton.elim _ _
  have h₃ : instDecidableEqFin 10 j 1 = isFalse ho := Subsingleton.elim _ _
  simp only [h₁,h₂,h₃,id]
  let t := if j=1 then meanAnchor else gammaAnchor
  let a := if j=0 then firstAnchor else t
  have e₁ : raw j=a := by unfold raw; exact ite_eq_left hl
  have e₂ : a=t := ite_eq_right hz
  have e₃ : t=gammaAnchor := ite_eq_right ho
  change (Eq.mpr (congrArg Model e₁)
    (Eq.mpr (congrArg Model e₂) (Eq.mpr (congrArg Model e₃) gammaM))).value = _
  rw [value_transport_rev e₁,value_transport_rev e₂,value_transport_rev e₃]

theorem rawM_force (j : Fin 10) (hl : ¬j.val<3) (hu : j.val<6) :
    (rawM j).value=(forceM j.val).value := by
  unfold rawM
  have h₁ : Nat.decLt j.val 3 = isFalse hl := Subsingleton.elim _ _
  have h₂ : Nat.decLt j.val 6 = isTrue hu := Subsingleton.elim _ _
  simp only [h₁,h₂, id]
  let r := if j.val<6 then force j.val else
    if j.val<9 then kinematics (j.val-3) else distanceRow
  have e₁ : raw j=r := by unfold raw; exact ite_eq_right hl
  have e₂ : r=force j.val := ite_eq_left hu
  change (Eq.mpr (congrArg Model e₁) (Eq.mpr (congrArg Model e₂) (forceM j.val))).value = _
  rw [value_transport_rev e₁,value_transport_rev e₂]

theorem rawM_kinematics (j : Fin 10) (h₁ : ¬j.val<3) (h₂ : ¬j.val<6) (h₃ : j.val<9) :
    (rawM j).value=(kinematicsM (j.val-3)).value := by
  unfold rawM
  have h₁' : Nat.decLt j.val 3 = isFalse h₁ := Subsingleton.elim _ _
  have h₂' : Nat.decLt j.val 6 = isFalse h₂ := Subsingleton.elim _ _
  have h₃' : Nat.decLt j.val 9 = isTrue h₃ := Subsingleton.elim _ _
  simp only [h₁',h₂',h₃',id]
  let t := if j.val<9 then kinematics (j.val-3) else distanceRow
  let r := if j.val<6 then force j.val else t
  have e₁ : raw j=r := by unfold raw; exact ite_eq_right h₁
  have e₂ : r=t := ite_eq_right h₂
  have e₃ : t=kinematics (j.val-3) := ite_eq_left h₃
  change (Eq.mpr (congrArg Model e₁)
    (Eq.mpr (congrArg Model e₂) (Eq.mpr (congrArg Model e₃) (kinematicsM (j.val-3))))).value = _
  rw [value_transport_rev e₁,value_transport_rev e₂,value_transport_rev e₃]

theorem rawM_distance (j : Fin 10) (h₁ : ¬j.val<3) (h₂ : ¬j.val<6) (h₃ : ¬j.val<9) :
    (rawM j).value=distanceM.value := by
  unfold rawM
  have h₁' : Nat.decLt j.val 3 = isFalse h₁ := Subsingleton.elim _ _
  have h₂' : Nat.decLt j.val 6 = isFalse h₂ := Subsingleton.elim _ _
  have h₃' : Nat.decLt j.val 9 = isFalse h₃ := Subsingleton.elim _ _
  simp only [h₁',h₂',h₃',id]
  let t := if j.val<9 then kinematics (j.val-3) else distanceRow
  let r := if j.val<6 then force j.val else t
  have e₁ : raw j=r := by unfold raw; exact ite_eq_right h₁
  have e₂ : r=t := ite_eq_right h₂
  have e₃ : t=distanceRow := ite_eq_right h₃
  change (Eq.mpr (congrArg Model e₁)
    (Eq.mpr (congrArg Model e₂) (Eq.mpr (congrArg Model e₃) distanceM))).value = _
  rw [value_transport_rev e₁,value_transport_rev e₂,value_transport_rev e₃]

theorem forceM_three (j : ℕ) (h : j=3) :
    (forceM j).value = ((xM 1).add ((((gravityM j).add (derivM (j+3))).add
      (((squareM omegaM).mul (xM 3)).scale (-1))).add ((omegaM.mul (xM 7)).scale 2))).value := by
  unfold forceM
  have hd : instDecidableEqNat j 3 = isTrue h := Subsingleton.elim _ _
  simp only [hd,id]
  let g := (gravityM j).add (derivM (j+3))
  let b := ((squareM omegaM).mul (xM 3)).scale (-1)
  let a := (omegaM.mul (xM 7)).scale 2
  have e : force j=(x 1).add ((((gravity j).add (derivX (j+3))).add
      (((square omega).mul (x 3)).scale (-1))).add ((omega.mul (x 7)).scale 2)) := by
    unfold force
    exact ite_eq_left h
  change (Eq.mpr (congrArg Model e) ((xM 1).add ((g.add b).add a))).value = _
  rw [value_transport_rev e]

theorem forceM_four (j : ℕ) (h₃ : j≠3) (h₄ : j=4) :
    (forceM j).value = ((((gravityM j).add (derivM (j+3))).add
      (((squareM omegaM).mul (xM 4)).scale (-1))).add ((omegaM.mul (xM 6)).scale (-2))).value := by
  unfold forceM
  have hd₃ : instDecidableEqNat j 3 = isFalse h₃ := Subsingleton.elim _ _
  have hd₄ : instDecidableEqNat j 4 = isTrue h₄ := Subsingleton.elim _ _
  simp only [hd₃,hd₄,id]
  let g := (gravityM j).add (derivM (j+3))
  let b := ((squareM omegaM).mul (xM 4)).scale (-1)
  let a := (omegaM.mul (xM 6)).scale (-2)
  let d := (gravity j).add (derivX (j+3))
  let r := if j=4 then (d.add (((square omega).mul (x 4)).scale (-1))).add
      ((omega.mul (x 6)).scale (-2)) else d
  have e : force j=r := by unfold force; exact ite_eq_right h₃
  have e' : r=(d.add (((square omega).mul (x 4)).scale (-1))).add
      ((omega.mul (x 6)).scale (-2)) := ite_eq_left h₄
  change (Eq.mpr (congrArg Model e) (Eq.mpr (congrArg Model e') ((g.add b).add a))).value = _
  rw [value_transport_rev e,value_transport_rev e']

theorem forceM_other (j : ℕ) (h₃ : j≠3) (h₄ : j≠4) :
    (forceM j).value = ((gravityM j).add (derivM (j+3))).value := by
  unfold forceM
  have hd₃ : instDecidableEqNat j 3 = isFalse h₃ := Subsingleton.elim _ _
  have hd₄ : instDecidableEqNat j 4 = isFalse h₄ := Subsingleton.elim _ _
  simp only [hd₃,hd₄,id]
  let d := (gravity j).add (derivX (j+3))
  let r := if j=4 then (d.add (((square omega).mul (x 4)).scale (-1))).add
      ((omega.mul (x 6)).scale (-2)) else d
  have e : force j=r := by unfold force; exact ite_eq_right h₃
  have e' : r=d := ite_eq_right h₄
  change (Eq.mpr (congrArg Model e) (Eq.mpr (congrArg Model e')
    ((gravityM j).add (derivM (j+3))))).value = _
  rw [value_transport_rev e,value_transport_rev e']

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
