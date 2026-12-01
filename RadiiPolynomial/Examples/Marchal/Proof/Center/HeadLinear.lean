import RadiiPolynomial.Examples.Marchal.Proof.Family.SymmetrySpace
import RadiiPolynomial.Examples.Marchal.Proof.Family.HeadMatrix
import RadiiPolynomial.Examples.Marchal.Proof.Signed.HeadFormula

/-! The time head with the author's weighted row coordinates. Compression
uses a contractive atom lift, and expansion separately inserts the time
modes into the product coefficient carrier. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.Residual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Complex (I)
open scoped ENNReal BigOperators

set_option maxRecDepth 4096
noncomputable section

abbrev Head := PiLp 1 (fun _ : Fin activeRows => Parameters)

theorem sumNorm {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    (x : PiLp 1 (fun _ : ι => V)) : ‖x‖ = ∑ i, ‖x i‖ := by
  rw [PiLp.norm_eq_sum (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  norm_num

def injectL {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℂ V] (i : ι) : V →L[ℂ] PiLp 1 (fun _ : ι => V) := by
  let f : V →ₗ[ℂ] PiLp 1 (fun _ : ι => V) :=
    { toFun := fun x => PiLp.single 1 i x
      map_add' := fun _ _ => PiLp.single_add 1 i
      map_smul' := fun c x => by
        ext j
        change (PiLp.single 1 i (c • x) : PiLp 1 (fun _ : ι => V)) j =
          c • (PiLp.single 1 i x : PiLp 1 (fun _ : ι => V)) j
        by_cases h : j = i <;> simp [h] }
  exact f.mkContinuous 1 (by
    intro x
    change ‖(PiLp.single 1 i x : PiLp 1 (fun _ : ι => V))‖ ≤ 1*‖x‖
    simp)

@[simp] theorem injectL_apply {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (i : ι) (v : V) :
    injectL i v = PiLp.single 1 i v := rfl

@[simp] theorem injectL_norm {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (i : ι) (v : V) :
    ‖injectL i v‖ = ‖v‖ := by simp

def mirrored (j : Fin 10) : Bool := decide (3 ≤ j.val ∧ j.val ≤ 8)
def sineLane (j : Fin 10) : Bool := decide (j = 4 ∨ j = 6 ∨ j = 8)

def rowKey (j : Fin 10) (k : ℤ) : Fin 10 × ℤ :=
  (j,if mirrored j then (k.natAbs:ℤ) else k)

def headRow (i : Fin activeRows) : Fin 10 × ℤ := layout[i.val]!

def headKey (i : Fin activeRows) : Fin 10 × ℤ := rowKey (headRow i).1 (headRow i).2

def locate (j : Fin 10) (k : ℤ) : Option (Fin activeRows) :=
  (List.finRange activeRows).find? fun i => headKey i == rowKey j k

def analysisPhase (j : Fin 10) (k : ℤ) : ℂ :=
  if sineLane j then if k < 0 then -I else I else 1

theorem norm_analysisPhase (j : Fin 10) (k : ℤ) : ‖analysisPhase j k‖ = 1 := by
  simp only [analysisPhase]
  split_ifs <;> simp

def paramAtom (n : ℤ) : Parameters := single n (1:ℂ)

@[simp] theorem norm_paramAtom (n : ℤ) : ‖paramAtom n‖ = 1 := by
  simp [paramAtom,norm_single,WeightedScalar.fiberTrivialization_weight,
    parameterWeight,unitWeight]

def sourceColumn (j : Fin 10) (p : ℤ×ℤ) : Head :=
  match locate j p.1 with
  | none => 0
  | some i => PiLp.single 1 i ((((timeWeight p.1:ℝ):ℂ)*analysisPhase j p.1) • paramAtom p.2)

theorem sourceColumn_bound (j : Fin 10) (p : ℤ×ℤ) :
    ‖sourceColumn j p‖ ≤
      1 * FiberTrivialization.weight (E := WeightedScalar ℂ (prodWeight timeWeight parameterWeight)) p := by
  rw [one_mul, WeightedScalar.fiberTrivialization_weight]
  change ‖sourceColumn j p‖ ≤ timeWeight p.1 * 1
  unfold sourceColumn
  have hp : 0 ≤ timeWeight p.1 := PosWeight.weight_nonneg _
  split
  · simp [hp]
  · rw [PiLp.norm_single,norm_smul,norm_mul,norm_analysisPhase,norm_paramAtom,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
    simp

def compressPart (j : Fin 10) : Family →L[ℂ] Head :=
  liftCLM (sourceColumn j) 1 (sourceColumn_bound j)

def compress : Ambient →L[ℂ] Head :=
  ∑ j : Fin 10, (compressPart j).comp (PiLp.proj (𝕜 := ℂ) 1 (fun _ : Fin 10 => Family) j)

theorem norm_compress_le : ‖compress‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  unfold compress
  rw [sum_apply, one_mul, sumNorm x]
  change ‖∑ j : Fin 10, compressPart j (x j)‖ ≤ _
  refine (norm_sum_le Finset.univ (fun j : Fin 10 => compressPart j (x j))).trans
    (Finset.sum_le_sum fun j _ => ?_)
  change ‖compressPart j (x j)‖ ≤ ‖x j‖
  exact (norm_liftCLM_apply_le _ _ _ _).trans_eq (one_mul _)

def timeInsert (k : ℤ) : Parameters →L[ℂ] Family :=
  liftCLM (fun n => (single (k,n) (1:ℂ) : Family)) (timeWeight k) (by
    intro n
    simp [norm_single,WeightedScalar.fiberTrivialization_weight,prodWeight,parameterWeight,unitWeight])

theorem timeInsert_apply_le (k : ℤ) (v : Parameters) :
    ‖timeInsert k v‖ ≤ timeWeight k * ‖v‖ := norm_liftCLM_apply_le _ _ _ _

def doubleLane (j : Fin 10) (k : ℤ) : Bool := mirrored j && decide (k ≠ 0)

def realHeadWeight (i : Fin activeRows) : ℝ :=
  let (j,k) := headRow i
  (if doubleLane j k then 2 else 1) * timeWeight k

theorem realHeadWeight_pos (i : Fin activeRows) : 0 < realHeadWeight i := by
  unfold realHeadWeight
  exact mul_pos (by split_ifs <;> norm_num) (PosWeight.weight_pos _)

def insertionPhase (j : Fin 10) (k : ℤ) : ℂ := star (analysisPhase j k)

theorem norm_insertionPhase (j : Fin 10) (k : ℤ) : ‖insertionPhase j k‖ = 1 := by
  simp [insertionPhase,norm_analysisPhase]

def laneInsert (j : Fin 10) (k : ℤ) : Parameters →L[ℂ] Family :=
  let f := insertionPhase j k • timeInsert k
  if doubleLane j k then f + insertionPhase j (-k) • timeInsert (-k) else f

theorem laneInsert_apply_le (i : Fin activeRows) (v : Parameters) :
    ‖laneInsert (headRow i).1 (headRow i).2 v‖ ≤ realHeadWeight i * ‖v‖ := by
  rcases hrow : headRow i with ⟨j,k⟩
  have hmode (l : ℤ) : ‖(insertionPhase j l • timeInsert l) v‖ ≤ timeWeight l * ‖v‖ := by
    change ‖insertionPhase j l • timeInsert l v‖ ≤ _
    rw [norm_smul,norm_insertionPhase,one_mul]
    exact timeInsert_apply_le l v
  unfold realHeadWeight
  rw [hrow]
  change ‖laneInsert j k v‖ ≤ (if doubleLane j k then 2 else 1) * timeWeight k * ‖v‖
  unfold laneInsert
  split
  · rw [add_apply]
    calc
      _ ≤ ‖(insertionPhase j k • timeInsert k) v‖ +
          ‖(insertionPhase j (-k) • timeInsert (-k)) v‖ := norm_add_le _ _
      _ ≤ timeWeight k * ‖v‖ + timeWeight (-k) * ‖v‖ := add_le_add (hmode k) (hmode (-k))
      _ = _ := by simp [timeWeight, Int.natAbs_neg]; ring
  · simpa only [one_mul] using hmode k

def expandCol (i : Fin activeRows) : Parameters →L[ℂ] Ambient :=
  let c : ℂ := ((realHeadWeight i)⁻¹:ℝ)
  (injectL (headRow i).1).comp (c • laneInsert (headRow i).1 (headRow i).2)

theorem norm_expandCol_apply (i : Fin activeRows) (v : Parameters) :
    ‖expandCol i v‖ ≤ ‖v‖ := by
  unfold expandCol
  simp only [ContinuousLinearMap.comp_apply,injectL_norm,smul_apply,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (realHeadWeight_pos i))]
  calc
    _ ≤ (realHeadWeight i)⁻¹*(realHeadWeight i * ‖v‖) :=
      mul_le_mul_of_nonneg_left (laneInsert_apply_le i v) (inv_pos.mpr (realHeadWeight_pos i)).le
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (realHeadWeight_pos i).ne', one_mul]

def expand : Head →L[ℂ] Ambient :=
  ∑ i : Fin activeRows, (expandCol i).comp (PiLp.proj (𝕜 := ℂ) 1 (fun _ : Fin activeRows => Parameters) i)

set_option maxHeartbeats 1000000 in
theorem norm_expand_le : ‖expand‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖(∑ i : Fin activeRows, (expandCol i).comp
    (PiLp.proj (𝕜 := ℂ) 1 (fun _ : Fin activeRows => Parameters) i)) v‖ ≤ 1 * ‖v‖
  rw [sum_apply, one_mul]
  change ‖∑ i : Fin activeRows, expandCol i (v i)‖ ≤ ‖v‖
  calc
    _ ≤ ∑ i : Fin activeRows, ‖expandCol i (v i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin activeRows, ‖v i‖ := Finset.sum_le_sum (fun i _ => norm_expandCol_apply i _)
    _ = ‖v‖ := (sumNorm v).symm

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
