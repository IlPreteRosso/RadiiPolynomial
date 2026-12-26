import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.ColumnAlgebra

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.ShootingResidual

/-! The sparse column layout of the actual shooting residual. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open Finset Matrix

def flowRow (n : Fin 160) (i : Fin 3) : Index := row ⟨n.val+1,by omega⟩ i

def stepSign (n : Fin 160) : ℝ := if n.val=159 then 1 else -1

structure SecantData where
  state : Fin 160 → Matrix (Fin 3) (Fin 3) ℝ
  time : Fin 160 → Spatial
  unstable : Spatial
  stable : Spatial

def bodyColumn (D : SecantData) (n : Fin 160) (i : Fin 3) : List (Index×ℝ) :=
  (position n i,1) :: List.ofFn (fun l : Fin 3 => (flowRow n l,stepSign n*D.state n l i))

def boundaryColumn (D : SecantData) (unstable : Bool) : List (Index×ℝ) :=
  if unstable then List.ofFn (fun i : Fin 3 => (row 0 i,-D.unstable i))
  else List.ofFn (fun i : Fin 3 => (row 160 i,-D.stable i))

def timeEntry (D : SecantData) (k : Index) : ℝ :=
  if (rowBlock k).val=0 then 0
  else
    let n : Fin 160 := ⟨(rowBlock k).val-1,by omega⟩
    stepSign n * D.time n (rowComponent k)

def timeEntries (D : SecantData) : List (Index×ℝ) := List.ofFn (fun k : Index => (k,timeEntry D k))

def rawColumns (D : SecantData) (k : Index) : List (Index×ℝ) :=
  if hk : k.val<480 then bodyColumn D ⟨k.val/3,by omega⟩ (rowComponent k)
  else if k=unstablePhase then boundaryColumn D true
  else if k=stablePhase then boundaryColumn D false
  else timeEntries D

private theorem position_row (n : Fin 160) (i : Fin 3) :
    position n i=row ⟨n.val,by omega⟩ i := rfl

private theorem row_eq_iff (v w : Fin 161) (i k : Fin 3) :
    row v i=row w k ↔ v.val=w.val ∧ i=k := by
  constructor
  · intro h
    exact ⟨by simpa only [rowBlock_row] using congrArg (fun j => (rowBlock j).val) h,
      by simpa only [rowComponent_row] using congrArg rowComponent h⟩
  · rintro ⟨h,rfl⟩
    rw [show v=w from Fin.ext h]

@[simp] theorem rawColumns_body (D : SecantData) (n : Fin 160) (i : Fin 3) :
    rawColumns D (position n i)=bodyColumn D n i := by
  have h : (position n i).val<480 := by change 3*n.val+i.val<480; omega
  have hn : (⟨(position n i).val/3,by omega⟩ : Fin 160)=n := by
    apply Fin.ext
    change (3*n.val+i.val)/3=n.val
    omega
  rw [rawColumns,dite_eq_left h,hn,position_row,rowComponent_row]

@[simp] theorem rawColumns_unstable (D : SecantData) :
    rawColumns D unstablePhase=boundaryColumn D true := by
  norm_num [rawColumns,unstablePhase]
@[simp] theorem rawColumns_stable (D : SecantData) :
    rawColumns D stablePhase=boundaryColumn D false := by
  norm_num [rawColumns,stablePhase,unstablePhase]
@[simp] theorem rawColumns_time (D : SecantData) :
    rawColumns D duration=timeEntries D := by
  norm_num [rawColumns,duration,stablePhase,unstablePhase]

private theorem bodyColumn_at (D : SecantData) (n : Fin 160) (k : Fin 3)
    (r : Fin 161) (i : Fin 3) :
    columnVector (bodyColumn D n k) (row r i) =
      (if r.val=n.val ∧ i=k then 1 else 0) +
        (if r.val=n.val+1 then stepSign n*D.state n i k else 0) := by
  rw [bodyColumn,columnVector_cons,position_row,columnVector_at_fn]
  simp only [row_eq_iff]
  congr 1
  simp only [flowRow,row_eq_iff]
  by_cases h : r.val=n.val+1
  · simp [h,Finset.sum_ite_eq]
  · simp [h]

private theorem unstable_at (D : SecantData) (r : Fin 161) (i : Fin 3) :
    columnVector (boundaryColumn D true) (row r i) =
      if r.val=0 then -D.unstable i else 0 := by
  rw [boundaryColumn,ite_eq_left rfl,columnVector_at_fn]
  simp only [row_eq_iff,Fin.val_zero]
  by_cases h : r.val=0 <;> simp [h,Finset.sum_ite_eq]

private theorem stable_at (D : SecantData) (r : Fin 161) (i : Fin 3) :
    columnVector (boundaryColumn D false) (row r i) =
      if r.val=160 then -D.stable i else 0 := by
  rw [boundaryColumn,ite_eq_right (by decide : ¬false=true),columnVector_at_fn]
  simp only [row_eq_iff]
  by_cases h : r.val=160 <;> simp [h,Finset.sum_ite_eq]

private theorem time_at (D : SecantData) (r : Fin 161) (i : Fin 3) :
    columnVector (timeEntries D) (row r i) =
      if h:r.val=0 then 0 else stepSign ⟨r.val-1,by omega⟩*D.time ⟨r.val-1,by omega⟩ i := by
  rw [timeEntries,columnVector_at_fn]
  simp [Finset.sum_ite_eq,timeEntry,rowBlock_row,rowComponent_row]

private def splitAxes : ((Fin 160×Fin 3) ⊕ Fin 3) ≃ Index :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

private theorem split_body (n : Fin 160) (i : Fin 3) :
    splitAxes (.inl (n,i))=position n i := by
  apply Fin.ext
  change i.val+3*n.val=3*n.val+i.val
  omega

private theorem split_phase (i : Fin 3) :
    splitAxes (.inr i)=(![unstablePhase,stablePhase,duration] : Fin 3→Index) i := by
  fin_cases i <;> rfl

private theorem sum_over_axes (g : Index→ℝ) :
    (∑ k : Index, g k) =
      (∑ n : Fin 160,∑ i : Fin 3, g (position n i)) +
        g unstablePhase + g stablePhase + g duration := by
  have hp : (∑ k : Fin 3, g (splitAxes (.inr k))) =
      g unstablePhase+g stablePhase+g duration := by
    simp only [split_phase,Fin.sum_univ_succ,Fin.sum_univ_zero,
      Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
    ring
  rw [←splitAxes.sum_comp g,Fintype.sum_sum_type]
  change (∑ i : Fin 160×Fin 3, g (splitAxes (.inl i)))+
    (∑ k : Fin 3, g (splitAxes (.inr k))) = _
  rw [hp,Fintype.sum_prod_type]
  simp only [split_body]
  ring

private theorem sum_if_index (m : ℕ) (g : Fin 160→ℝ) :
    (∑ n : Fin 160, if m=n.val then g n else 0) =
      if hm:m<160 then g ⟨m,hm⟩ else 0 := by
  by_cases hm : m<160
  · rw [dite_eq_left hm]
    have he (n : Fin 160) : m=n.val ↔ (⟨m,hm⟩:Fin 160)=n := by
      exact ⟨fun he => Fin.ext (show (⟨m,hm⟩:Fin 160).val=n.val from he),
        fun he => congrArg Fin.val he⟩
    simp_rw [he]
    simp [Finset.sum_ite_eq]
  · rw [dite_eq_right hm]
    apply Finset.sum_eq_zero
    intro n hn
    apply ite_eq_right
    intro h
    exact hm (by simpa only [h] using n.isLt)

def stateDelta (δ : Coordinates) (n : Fin 160) : Spatial := fun i => δ (position n i)

def bodyStep (D : SecantData) (δ : Coordinates) (n : Fin 160) : Spatial :=
  (D.state n).mulVec (stateDelta δ n) + δ duration • D.time n

def linearRow (D : SecantData) (δ : Coordinates) (r : Fin 161) (i : Fin 3) : ℝ :=
  if r.val=0 then δ (position 0 i)-δ unstablePhase*D.unstable i
  else
    let n : Fin 160 := ⟨r.val-1,by omega⟩
    if hr:r.val<160 then δ (position ⟨r.val,hr⟩ i)-bodyStep D δ n i
    else bodyStep D δ n i-δ stablePhase*D.stable i

theorem linearRow_from_columns (D : SecantData) (δ : Coordinates) (r : Fin 161) (i : Fin 3) :
    (∑ k : Index, δ k * columnVector (rawColumns D k) (row r i))=linearRow D δ r i := by
  rw [sum_over_axes]
  simp only [rawColumns_body,bodyColumn_at,rawColumns_unstable,unstable_at,
    rawColumns_stable,stable_at,rawColumns_time,time_at]
  have bodies :
      (∑ n : Fin 160,∑ k : Fin 3, δ (position n k) *
          ((if r.val=n.val ∧ i=k then 1 else 0)+
            (if r.val=n.val+1 then stepSign n*D.state n i k else 0))) =
        (∑ n : Fin 160, if r.val=n.val then δ (position n i) else 0) +
        (∑ n : Fin 160, if r.val=n.val+1 then stepSign n*(D.state n).mulVec (stateDelta δ n) i else 0) := by
    simp_rw [mul_add,Finset.sum_add_distrib]
    refine congrArg₂ HAdd.hAdd ?_ ?_
    · refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h : r.val=n.val <;> simp [h,mul_ite,Finset.sum_ite_eq]
    · refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h : r.val=n.val+1
      · simp only [h,ite_true,Matrix.mulVec,dotProduct,stateDelta,Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      · simp [h]
  rw [bodies,sum_if_index]
  by_cases h0 : r.val=0
  · have hstep : (∑ n : Fin 160, if r.val=n.val+1 then
          stepSign n*(D.state n).mulVec (stateDelta δ n) i else 0)=0 := by
      apply Finset.sum_eq_zero
      intro n hn
      rw [ite_eq_right (by omega)]
    simp [linearRow,h0,sub_eq_add_neg]
  · let n : Fin 160 := ⟨r.val-1,by omega⟩
    have hs (k : Fin 160) : r.val=k.val+1 ↔ k=n := by
      constructor
      · intro h
        apply Fin.ext
        change k.val=r.val-1
        omega
      · rintro rfl
        change r.val=r.val-1+1
        omega
    simp only [hs,Finset.sum_ite_eq',mem_univ,ite_true]
    by_cases hr : r.val<160
    · have hs' : r.val≠160 := by omega
      have hn : n.val≠159 := by dsimp only [n]; omega
      simp [linearRow,bodyStep,stepSign,h0,hs',hr,hn,n,Pi.smul_apply,smul_eq_mul]; ring
    · have hs' : r.val=160 := by omega
      have hn : n.val=159 := by dsimp only [n]; omega
      simp [linearRow,bodyStep,stepSign,hs',n,Pi.smul_apply,smul_eq_mul]; ring

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
