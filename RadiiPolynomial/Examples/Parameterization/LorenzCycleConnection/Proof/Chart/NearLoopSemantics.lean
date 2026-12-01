import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.NearColumnArithmetic

/-! The near bound is the maximum of the individual signed column charges. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

private theorem max_fold_ge {α : Type*} [LinearOrder α] (xs : List α) (b : α) :
    b ≤ xs.foldl max b := by
  induction xs generalizing b with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left b x).trans (ih (max b x))

private theorem max_fold_mem {α : Type*} [LinearOrder α] (xs : List α) (b x : α)
    (hx : x ∈ xs) : x ≤ xs.foldl max b := by
  induction xs generalizing b with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · exact (le_max_right b x).trans (max_fold_ge ys (max b x))
    · exact ih (max b y) hy

private theorem charge_le_bound (v : Array GI) (cs : Array ℕ) (n : ℕ)
    (j : Fin 3) (k : Fin 401) :
    nearClosed v cs n j ((k.val:ℤ)-200) ≤ nearBound v cs n := by
  unfold nearBound
  apply max_fold_mem
  exact List.mem_flatMap.mpr ⟨k, List.mem_finRange _, List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩⟩

theorem generic_near_closure (o : Label) (order : ℕ) : NearClosure o order := by
  intro j k
  exact charge_le_bound _ _ _ j k

theorem nearClosed_at (o : Label) (n : ℕ)
    (j : Fin 3) (k : ℤ) (hk : k.natAbs≤200) :
    nearClosed (center o) (allColumnMasses (inverseMatrix o n)) n j k ≤
      nearBound (center o) (allColumnMasses (inverseMatrix o n)) n := by
  let q : Fin 401 := ⟨(k+200).toNat,by omega⟩
  have hq : (q.val:ℤ)-200=k := by dsimp [q];omega
  simpa only [hq] using generic_near_closure o n j q

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
