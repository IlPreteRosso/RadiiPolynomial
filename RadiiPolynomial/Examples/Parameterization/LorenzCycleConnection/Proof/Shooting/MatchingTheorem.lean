import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.CenterBounds

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.VariationEndpoint

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.ParameterSecants

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.RawColumns

/-! Complete finite matching with the true chart traces supplied by
their explicit perturbation budgets. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open Metric Set Finset

private theorem forall₂_ofFn {n : ℕ} {α β : Type*} {R : α→β→Prop}
    {f : Fin n→α} {g : Fin n→β} (h : ∀ i, R (f i) (g i)) :
    List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ,List.ofFn_succ]
      exact List.Forall₂.cons (h 0) (ih (fun i=>h i.succ))

private theorem numerical_column_at (k : Index) : enclosedColumns[k.val]! = coordColumn k :=
  listTable_lookup coordColumn k

private theorem sign_enclosure (n : Fin 160) {b : QInterval} {v : ℝ}
    (h : b.Contains v) :
    (if n.val=159 then b else QInterval.neg b).Contains (stepSign n*v) := by
  unfold stepSign
  by_cases hn : n.val=159
  · simp only [ite_eq_left hn,one_mul]
    exact h
  · simp only [ite_eq_right hn,neg_one_mul]
    exact QInterval.neg_contains h

private theorem numerical_columns_match (D : SecantData)
    (hstate : ∀ (j : Fin 160) (i k : Fin 3),
      (variationalEndpointBox j k i).Contains (D.state j i k))
    (htime : ∀ (j : Fin 160) (i : Fin 3),
      (rawDurationBox j i).Contains (D.time j i))
    (hP : ∀ i, (chartColumnBox 0 i).Contains (D.unstable i))
    (hQ : ∀ i, (chartColumnBox 1 i).Contains (D.stable i))
    (k : Index) :
    List.Forall₂ EntryMatches (enclosedColumns[k.val]!) (rawColumns D k) := by
  rw [numerical_column_at,coordColumn,rawColumns]
  by_cases hk : k.val<480
  · rw [dite_eq_left hk,dite_eq_left hk,bodyColumn]
    let j : Fin 160 := ⟨k.val/3,by omega⟩
    let i := rowComponent k
    have hpos : position j i=k := by
      apply Fin.ext
      change 3*(k.val/3)+k.val%3=k.val
      omega
    refine List.Forall₂.cons ?_ (forall₂_ofFn (fun t=>?_))
    · refine ⟨hpos.symm,?_⟩
      change (QInterval.point 1).Contains (1:ℝ)
      simpa only [Rat.cast_one] using QInterval.point_contains 1
    · exact ⟨rfl,sign_enclosure j (hstate j t i)⟩
  · rw [dite_eq_right hk,dite_eq_right hk]
    by_cases hP' : k=unstablePhase
    · rw [ite_eq_left hP',ite_eq_left hP',boundaryColumn,ite_eq_left rfl]
      exact forall₂_ofFn (fun i => ⟨rfl,QInterval.neg_contains (hP i)⟩)
    · rw [ite_eq_right hP',ite_eq_right hP']
      by_cases hQ' : k=stablePhase
      · rw [ite_eq_left hQ',ite_eq_left hQ',boundaryColumn,ite_eq_right (by decide : ¬false=true)]
        exact forall₂_ofFn (fun i => ⟨rfl,QInterval.neg_contains (hQ i)⟩)
      · rw [ite_eq_right hQ',ite_eq_right hQ',timeEntries]
        apply forall₂_ofFn
        intro q
        refine ⟨rfl,?_⟩
        let r := rowBlock q
        let i := rowComponent q
        by_cases hr : r.val=0
        · change QInterval.Contains (if r.val=0 then _ else _) (if r.val=0 then _ else _)
          simpa only [ite_eq_left hr,Rat.cast_zero] using QInterval.point_contains 0
        · change QInterval.Contains (if r.val=0 then _ else _) (if r.val=0 then _ else _)
          simp only [ite_eq_right hr]
          let j : Fin 160 := ⟨r.val-1,by omega⟩
          exact sign_enclosure j (htime j i)

private theorem all_rows_present (p : Index) : row (rowBlock p) (rowComponent p)=p := by
  apply Fin.ext
  change 3*(p.val/3)+p.val%3=p.val
  omega

private theorem actual_delta_matches_linearRow {P Q : ℝ→Spatial} (x y : Coordinates)
    (D : SecantData)
    (hφ : P (physicalCoordinates x unstablePhase)-P (physicalCoordinates y unstablePhase) =
      (physicalCoordinates x unstablePhase-physicalCoordinates y unstablePhase) • D.unstable)
    (hψ : Q (physicalCoordinates x stablePhase)-Q (physicalCoordinates y stablePhase) =
      (physicalCoordinates x stablePhase-physicalCoordinates y stablePhase) • D.stable)
    (hbody : ∀ n : Fin 160, image x n-image y n =
      bodyStep D (physicalCoordinates x-physicalCoordinates y) n)
    (r : Fin 161) (i : Fin 3) :
    rawRow P Q x r i-rawRow P Q y r i =
      linearRow D (physicalCoordinates x-physicalCoordinates y) r i := by
  let δ := physicalCoordinates x-physicalCoordinates y
  unfold rawRow linearRow
  by_cases h0 : r.val=0
  · simp only [ite_eq_left h0,Pi.sub_apply]
    have hE := congrFun hφ i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hE
    unfold node
    linarith
  · simp only [ite_eq_right h0]
    let n : Fin 160 := ⟨r.val-1,by omega⟩
    have hE := congrFun (hbody n) i
    simp only [Pi.sub_apply] at hE
    by_cases hr : r.val<160
    · simp only [dite_eq_left hr,Pi.sub_apply]
      unfold node
      change
        (physicalCoordinates x (position ⟨r.val,hr⟩ i)-image x n i) -
            (physicalCoordinates y (position ⟨r.val,hr⟩ i)-image y n i) =
          (physicalCoordinates x (position ⟨r.val,hr⟩ i)-physicalCoordinates y (position ⟨r.val,hr⟩ i)) -
            bodyStep D δ n i
      linarith
    · simp only [dite_eq_right hr,Pi.sub_apply]
      have hF := congrFun hψ i
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hF
      change (image x n i-Q (physicalCoordinates x stablePhase) i) -
          (image y n i-Q (physicalCoordinates y stablePhase) i) =
        bodyStep D δ n i-(physicalCoordinates x stablePhase-physicalCoordinates y stablePhase)*D.stable i
      linarith

private theorem actual_shooting_secants {P E Q F : ℝ→Spatial}
    (hP : TraceControl 0 P E) (hQ : TraceControl 1 Q F)
    {x y : Coordinates} (hx : x∈closedBall normalCenter shootingRadius)
    (hy : y∈closedBall normalCenter shootingRadius) :
    ∃ J : Index→List (Index×ℝ),
      (∀ k, List.Forall₂ EntryMatches (enclosedColumns[k.val]!) (J k)) ∧
      ∀ i, step (shooting P Q) x i-step (shooting P Q) y i =
        ∑ k : Index, exactStepEntry J i k*(x k-y k) := by
  obtain ⟨U,hUE,hUb⟩ := chart_secant 0 hP
    (phase_coordinates_box hx 0) (phase_coordinates_box hy 0)
  obtain ⟨S,hSE,hSb⟩ := chart_secant 1 hQ
    (phase_coordinates_box hx 1) (phase_coordinates_box hy 1)
  have hh := valid_step hx
  have hFlow (n : Fin 160) := same_time_secant n (local_node_mem hx n) (local_node_mem hy n)
    hh.1.le hh.2 (node_certifiedState hx n)
    (show certifiedState (j:=n) (wide:=true) (node y n) (flightStep x) from
      ⟨ball_time_box hx,(node_certifiedState hy n).2⟩)
  choose V hVE hVb using hFlow
  have htime (n : Fin 160) := time_secant n hx hy
  choose W hWE hWb using htime
  let D : SecantData := ⟨V,W,U,S⟩
  have hb (n : Fin 160) :
      image x n-image y n=bodyStep D (physicalCoordinates x-physicalCoordinates y) n := by
    calc
      _ = (forward n (node x n) (flightStep x)-forward n (node y n) (flightStep x)) +
            (forward n (node y n) (flightStep x)-image y n) := by unfold image; abel
      _ = _ := by
        rw [←hVE n,hWE n]
        rfl
  refine ⟨rawColumns D,numerical_columns_match D hVb hWb hUb hSb,?_⟩
  have he :
      shooting P Q x - shooting P Q y =
        ∑ k : Index, (physicalCoordinates x k-physicalCoordinates y k) • columnVector (rawColumns D k) := by
    funext i
    let r := rowBlock i
    let d := rowComponent i
    have hi : row r d=i := all_rows_present i
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,shooting]
    rw [←hi]
    simp only [rowBlock_row,rowComponent_row]
    rw [actual_delta_matches_linearRow x y D hUE hSE hb]
    exact (linearRow_from_columns D (physicalCoordinates x-physicalCoordinates y) r d).symm
  exact step_of_raw_secant _ x y _ he

theorem finite_matching_exists {P E Q F : ℝ→Spatial}
    (hP : TraceControl 0 P E) (hQ : TraceControl 1 Q F) :
    ∃ u ∈ ball normalCenter shootingRadius,
      ∃ γ : Fin 160 → ℝ → Spatial,
        (∀ j, γ j 0=node u j ∧ ∀ t ∈ Icc (0:ℝ) (flightStep u),
          HasDerivWithinAt (γ j) (lorenz (γ j t)) (Icc (0:ℝ) (flightStep u)) t) ∧
        γ 0 0=P (physicalCoordinates u unstablePhase) ∧
        (∀ j k : Fin 160, k.val=j.val+1 → γ j (flightStep u)=γ k 0) ∧
        γ 159 (flightStep u)=Q (physicalCoordinates u stablePhase) := by
  have hQ' := contraction_of_secant_enclosures (shooting P Q)
    (fun x hx y hy => actual_shooting_secants hP hQ hx hy)
  exact (root_of_return_bounds _ (actual_shooting_Y hP hQ) hQ').imp fun _ h =>
    And.imp_right (matching_of_shooting_zero P Q (And.imp_left mem_ball.1 h).1.le) h

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
