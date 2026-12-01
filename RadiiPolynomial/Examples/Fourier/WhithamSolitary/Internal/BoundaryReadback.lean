import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.TailGridCheck
import Init.Data.Range.Lemmas

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

private theorem add_forIn (L : List ℕ) (f : ℕ→ℕ) (z : ℕ) :
    (forIn (m:=Id) L z (fun n s => pure (ForInStep.yield (s+f n)))) =
      z+(L.map f).sum := by
  induction L generalizing z with
  | nil => simp; rfl
  | cons n L ih =>
    rw [List.forIn_cons]
    change (forIn (m:=Id) L (z+f n) (fun n s => pure (ForInStep.yield (s+f n)))) = _
    rw [ih]
    simp [Nat.add_assoc]

private theorem sum_list_range (n : ℕ) (f : ℕ→ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,Fin.sum_univ_castSucc]
    simp only [List.map_singleton,List.sum_cons,List.sum_nil,add_zero,Fin.val_castSucc,Fin.val_last,ih]

theorem boundaryColumn_read (p : TailPacket) (j : ℕ) :
    boundaryColumn p j =
      (if j=0 then 2 else 1)*
        ∑ i : Fin (2*p.N), (highRowCeil p (p.N+1+i.val) j)^2 := by
  unfold boundaryColumn
  simp only [Id.run,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel, Nat.div_one,← List.range_eq_range',
    add_forIn,Nat.zero_add]
  change (if j=0 then _ else _) = _
  let f := fun i : ℕ => highRowCeil p (p.N+1+i) j * highRowCeil p (p.N+1+i) j
  have h := sum_list_range (2*p.N) f
  change (if j=0 then 2*((List.range (2*p.N)).map f).sum else ((List.range (2*p.N)).map f).sum) = _
  rw [h]
  split_ifs <;> simp [f,pow_two]

theorem boundaryBlock_read (w : WaveCase) :
    boundaryBlock w 0 (w.data.order+1) =
      ∑ j : Fin (w.data.order+1),
        (if j.val=0 then 2 else 1) *
          ∑ i : Fin (2*w.data.order), (highRowCeil (tailPacket w) (w.data.order+1+i.val) j.val)^2 := by
  unfold boundaryBlock
  simp only [Id.run,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.zero_add,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,← List.range_eq_range',
    add_forIn]
  change ((List.range (w.data.order+1)).map (boundaryColumn (tailPacket w))).sum = _
  rw [sum_list_range]
  apply Finset.sum_congr rfl
  intro j _
  exact boundaryColumn_read (tailPacket w) j.val

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
