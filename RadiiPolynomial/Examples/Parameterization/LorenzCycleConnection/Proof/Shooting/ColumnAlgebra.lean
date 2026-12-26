import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.BudgetSound

import Mathlib.Data.Fintype.BigOperators

/-! Sparse columns represent an exact secant in raw coordinates.
The weighted return combines those columns by ordinary linearity. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open Finset

def atom (k : Index) : Coordinates := fun i=>if i=k then 1 else 0
def columnVector (c : List (Index×ℝ)) : Coordinates :=
  (c.map (fun (k,x) => x • atom k)).sum

theorem return_atom (i k : Index) : archivedPreconditioner (atom k) i = (matrixQ i k:ℝ) := by
  rw [matrixQ_face]
  simp only [atom,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true]

theorem returned_column (i : Index) (c : List (Index×ℝ)) :
    archivedPreconditioner (columnVector c) i = sparseColumnValue c i := by
  induction c with
  | nil => simp [columnVector,sparseColumnValue]
  | cons t c ih =>
      obtain ⟨k,x⟩ := t
      have hcol : columnVector ((k,x)::c) = x • atom k + columnVector c := rfl
      have hvalue : sparseColumnValue ((k,x)::c) i =
          (matrixQ i k:ℝ)*x + sparseColumnValue c i := rfl
      simp only [hcol, hvalue, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, return_atom, ih, mul_comm x]

theorem columnVector_at_fn {n : ℕ} (c : Fin n→Index×ℝ) (i : Index) :
    columnVector (List.ofFn c) i = ∑ j : Fin n, if i=(c j).1 then (c j).2 else 0 := by
  simp only [columnVector,List.map_ofFn,Function.comp_def,List.sum_ofFn,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,atom,mul_ite,mul_one,mul_zero]

theorem columnVector_cons (p : Index×ℝ) (c : List (Index×ℝ)) (i : Index) :
    columnVector (p::c) i = (if i=p.1 then p.2 else 0)+columnVector c i := by
  simp only [columnVector,List.map_cons,List.sum_cons,Pi.add_apply,Pi.smul_apply,smul_eq_mul,atom,mul_ite,mul_one,mul_zero]

theorem step_of_raw_secant (F : Coordinates→Coordinates) (x y : Coordinates)
    (J : Index→List (Index×ℝ))
    (h : F x-F y=∑ k : Index, (physicalCoordinates x k-physicalCoordinates y k) • columnVector (J k))
    (i : Index) :
    step F x i-step F y i = ∑ k : Index, exactStepEntry J i k*(x k-y k) := by
  have hE := congrArg (fun v => archivedPreconditioner v i) h
  simp only [map_sub,map_sum,map_smul,Pi.sub_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,returned_column] at hE
  have hscale (k : Index) : physicalCoordinates x k-physicalCoordinates y k =
      (rowWeight k:ℝ)*(x k-y k) := by simp [physicalCoordinates]; ring
  simp only [hscale] at hE
  have hDiag : x i-y i = ∑ k : Index, (if i=k then (1:ℝ) else 0)*(x k-y k) := by
    simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true]
  calc
    _ = x i-y i-(archivedPreconditioner (F x) i-archivedPreconditioner (F y) i)/(rowWeight i:ℝ) := by
      simp only [step_apply,returnResidual,Pi.sub_apply,sub_div]
      ring
    _ = _ := by
      rw [hE,Finset.sum_div,hDiag]
      simp only [exactStepEntry,Rat.cast_div,sub_mul,Finset.sum_sub_distrib]
      refine congrArg₂ HSub.hSub rfl ?_
      apply Finset.sum_congr rfl
      intro k hk
      ring

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
