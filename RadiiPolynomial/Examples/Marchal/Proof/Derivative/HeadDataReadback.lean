import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CompactDot
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.NearLayoutSound

/-! Read the native packed check back as a norm bound on the exact
compact Laurent-polynomial action. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal.Internal.PackedGamma
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

def derivativeCellData (table : Array (ℤ×ℤ)) (col : ℕ) (i : Fin activeRows) : Array (ℤ×ℤ) :=
  Array.ofFn (fun n : Fin 201 =>
    table[(col*activeRows+i.val)*101+((n.val:ℤ)-100).natAbs]!)

def derivativeCell (table : Array (ℤ×ℤ)) (col : ℕ) (i : Fin activeRows) : CExpr :=
  witnessExpr (derivativeCellData table col i)

theorem packedShardInput_at (table : Array (ℤ×ℤ)) (col : ℕ) (i : Fin activeRows) :
    (packedShardInput table col)[i.val]! = PackedComplex.ofExpr (derivativeCell table col i) := by
  rw [packedShardInput,getElem!_pos _ _ (by simpa only [Array.size_ofFn] using i.isLt),
    Array.getElem_ofFn,packWitness_eq]
  rfl

theorem inversePackedArray_at (i j : Fin activeRows) :
    (inversePackedArray[i.val]!)[j.val]! = PackedComplex.ofExpr (inverseCell i j) := by
  have hrow : inversePackedArray[i.val]! = Array.ofFn (fun j : Fin activeRows =>
      packedInverse (sourceGroups[i.val/32]!).2.2 (i.val%32) j.val) := by
    unfold inversePackedArray
    rw [getElem!_pos _ _ (by simpa only [Array.size_ofFn] using i.isLt),Array.getElem_ofFn]
  rw [hrow,getElem!_pos _ _ (by simpa only [Array.size_ofFn] using j.isLt),Array.getElem_ofFn,
    packedInverse_eq]
  rfl

private theorem witness_degree (a : Array (ℤ×ℤ)) (ha : a.size≠0) :
    (witnessExpr a).re.poly.natDegree<a.size ∧ (witnessExpr a).im.poly.natDegree<a.size := by
  simp only [witnessExpr]
  constructor
  · have h := degree_table_lt (a.map Prod.fst) (by simpa only [Array.size_map] using ha)
    simpa only [Array.size_map] using h
  · have h := degree_table_lt (a.map Prod.snd) (by simpa only [Array.size_map] using ha)
    simpa only [Array.size_map] using h

private theorem derivativeCell_degree (table : Array (ℤ×ℤ)) (col : ℕ) (i : Fin activeRows) :
    DegreeBound (derivativeCell table col i) 200 := by
  let a := derivativeCellData table col i
  have ha : a.size=201 := by simp only [a,derivativeCellData,Array.size_ofFn]
  have h := witness_degree a (by rw [ha]; decide)
  rw [ha] at h
  exact ⟨Nat.le_of_lt_succ h.1, Nat.le_of_lt_succ h.2⟩

private theorem inverseCell_degree (i j : Fin activeRows) : DegreeBound (inverseCell i j) 40 := by
  let a := Array.ofFn (fun n : Fin 41 =>
    roundComplex ((sourceGroups[i.val/32]!).2.2)[((i.val%32*activeRows+j.val)*21)+
      ((n.val:ℤ)-20).natAbs]! scaleNat)
  have ha : a.size=41 := by simp only [a,Array.size_ofFn]
  have h := witness_degree a (by rw [ha]; decide)
  rw [ha] at h
  exact ⟨Nat.le_of_lt_succ h.1, Nat.le_of_lt_succ h.2⟩

theorem checkedShard_at (start count : ℕ) (text : String) (h : checkedShard start count text=true)
    (col : ℕ) (hc : col<count) :
    let A := inversePackedArray
    let D := packedShardInput (readShard start count text) col
    let b := packedColumnBudget A D (start+col)
    b.1=true ∧ 4*b.2*headWeightDenom ≤ returnGrid^2*nearWeightNum (start+col) := by
  rw [checkedShard_eq] at h
  unfold shardCheck at h
  have he := List.all_eq_true.mp h col (List.mem_range.mpr hc)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at he
  exact he

private theorem budget_div_transfer {n w H Q : ℝ} (hH : 0<H) (hQ : 0<Q)
    (h : 4*n*H ≤ Q^2*w) : n/(H*Q^2) ≤ (w/H^2)/4 := by
  have hh : H*Q^2>0 := by positivity
  apply (div_le_iff₀ hh).mpr
  have he : ((w/H^2)/4)*(H*Q^2) = Q^2*w/(4*H) := by
    field_simp [hH.ne']
  rw [he]
  apply (le_div_iff₀ (show 0<4*H by positivity)).mpr
  convert h using 1; ring

theorem checkedShard_head_bound (s count : ℕ) (text : String) (h : checkedShard s count text=true)
    (col : ℕ) (hc : col<count) (q : Fin nearColumnCount) (hq : q.val=s+col) :
    let D := derivativeCell (readShard s count text) col
    ‖WithLp.toLp 1 (compactMatrix.mulVec (decodeDerivativeInput D).ofLp) -
        headDirectionMask q.val‖ ≤ nearWeight q/4 := by
  let D := derivativeCell (readShard s count text) col
  let R := signedExpressionColumn D q.val
  let A := inversePackedArray
  let P := packedShardInput (readShard s count text) col
  have hnrm := checkedShard_at s count text h col hc
  change (packedColumnBudget A P (s+col)).1=true ∧
    4*(packedColumnBudget A P (s+col)).2*headWeightDenom ≤ returnGrid^2*nearWeightNum (s+col) at hnrm
  rw [←hq] at hnrm
  have hdegree (i : Fin activeRows) : DegreeBound (R i) 240 :=
    dotDegree _ _ _ (inverseCell_degree i) (derivativeCell_degree _ _)
      (identityOffset_Degree _)
  have hr (i : Fin activeRows) : PackedComplex.ofExpr (R i)=signedRowOf A P q.val i := by
    unfold R signedExpressionColumn signedRowOf
    conv_rhs =>
      simp only [A,P,inversePackedArray_at,packedShardInput_at,D]
      rw [packedDot_eq]
  change ‖WithLp.toLp 1 (compactMatrix.mulVec (decodeDerivativeInput D).ofLp) -
    headDirectionMask q.val‖ ≤ nearWeight q/4
  rw [←decoded_compactDot D q.val,nearWeight_readback]
  refine (norm_decodedColumn_le R A P q.val (fun i => Nat.lt_succ_of_le (hdegree i).1)
    (fun i => Nat.lt_succ_of_le (hdegree i).2) hr hnrm.1).trans ?_
  apply budget_div_transfer (by norm_num [headWeightDenom]) (by norm_num [returnGrid])
  exact_mod_cast hnrm.2

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
