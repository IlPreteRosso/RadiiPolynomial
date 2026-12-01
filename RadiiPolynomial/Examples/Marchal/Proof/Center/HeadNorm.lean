import RadiiPolynomial.Examples.Marchal.Proof.Center.HeadAction
import RadiiPolynomial.Examples.Marchal.Proof.Center.TypedTail

/-! The finite returned residual uses the signed output of each entire
matrix row before applying the triangle inequality. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.PackedPolynomial
open scoped ENNReal BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024

def outputGroups : Array (Array (ℤ×ℤ)) :=
  #[outputTable0,outputTable1,outputTable2,outputTable3,outputTable4,
    outputTable5,outputTable6,outputTable7,outputTable8]

def outputFor (i : Fin activeRows) := outputGroups[i.val/32]!

theorem checkedHeadRow (i : Fin activeRows) :
    headRowCheck (sourceGroups[i.val/32]!).2.2 (outputFor i) (i.val%32) := by
  let g := i.val/32
  let r := i.val%32
  have hi : i.val < 286 := i.isLt
  have hg : g < 9 := by dsimp [g]; omega
  have hr : r < 32 := by dsimp [r]; omega
  have hl : g=8 → r<30 := by dsimp [g,r]; omega
  change headRowCheck (sourceGroups[g]!).2.2 outputGroups[g]! r
  interval_cases g
  · exact headCheck0 ⟨r,hr⟩
  · exact headCheck1 ⟨r,hr⟩
  · exact headCheck2 ⟨r,hr⟩
  · exact headCheck3 ⟨r,hr⟩
  · exact headCheck4 ⟨r,hr⟩
  · exact headCheck5 ⟨r,hr⟩
  · exact headCheck6 ⟨r,hr⟩
  · exact headCheck7 ⟨r,hr⟩
  · exact headCheck8 ⟨r,hl rfl⟩

def headRowNumerator (tab : Array (ℤ×ℤ)) (r : ℕ) : ℕ :=
  ∑ k ∈ Finset.range 281, let a := tab[r*281+k]!; a.1.natAbs+a.2.natAbs

def actualHeadNumerator : ℕ :=
  let t := outputGroups
  ∑ i : Fin activeRows, headWeightNum i.val * headRowNumerator t[i.val/32]! (i.val%32)

open Finset

private theorem fold_add (xs : List ℕ) (f : ℕ→ℕ) (start : ℕ) :
    xs.foldl (fun s k => s+f k) start = start+(xs.map f).sum := by
  induction xs generalizing start with
  | nil => simp
  | cons a t ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

private theorem range_fold (f : ℕ→ℕ) (n : ℕ) :
    (List.range n).foldl (fun s k => s+f k) 0 = ∑ k ∈ range n, f k := by
  rw [fold_add,zero_add]
  simpa only [List.toFinset_range] using (List.sum_toFinset f List.nodup_range).symm

private theorem group_sum (tab : Array (ℤ×ℤ)) (off count : ℕ) :
    headGroupNumerator off count tab =
      ∑ r ∈ range count, headWeightNum (off+r)*headRowNumerator tab r := by
  unfold headGroupNumerator headRowNumerator
  simp_rw [add_assoc]
  rw [range_fold]
  apply sum_congr rfl
  intro r _
  rw [range_fold]

private theorem chunk_sum (tab : Array (Array (ℤ×ℤ))) (g m : ℕ) (hm : m≤32) :
    (∑ i ∈ range m, headWeightNum (32*g+i)*
      headRowNumerator tab[(32*g+i)/32]! ((32*g+i)%32)) =
      headGroupNumerator (32*g) m tab[g]! := by
  rw [group_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i<32 := (mem_range.mp hi).trans_le hm
  have hd : (32*g+i)/32=g := by omega
  have hr : (32*g+i)%32=i := by omega
  rw [hd,hr]

theorem actualHeadArith : actualHeadNumerator = totalHead := by
  let f : ℕ→ℕ := fun i =>
    headWeightNum i * headRowNumerator outputGroups[i/32]! (i%32)
  change (∑ i : Fin 286, f i.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  rw [show (286:ℕ)=256+30 by decide, sum_range_add f 256 30,
    show (256:ℕ)=224+32 by decide, sum_range_add f 224 32,
    show (224:ℕ)=192+32 by decide, sum_range_add f 192 32,
    show (192:ℕ)=160+32 by decide, sum_range_add f 160 32,
    show (160:ℕ)=128+32 by decide, sum_range_add f 128 32,
    show (128:ℕ)=96+32 by decide, sum_range_add f 96 32,
    show (96:ℕ)=64+32 by decide, sum_range_add f 64 32,
    show (64:ℕ)=32+32 by decide, sum_range_add f 32 32]
  dsimp only [f]
  have h0 := chunk_sum outputGroups 0 32 (by decide)
  simp only [Nat.mul_zero,Nat.zero_add] at h0
  rw [h0,
    chunk_sum outputGroups 1 32 (by decide),
    chunk_sum outputGroups 2 32 (by decide),
    chunk_sum outputGroups 3 32 (by decide),
    chunk_sum outputGroups 4 32 (by decide),
    chunk_sum outputGroups 5 32 (by decide),
    chunk_sum outputGroups 6 32 (by decide),
    chunk_sum outputGroups 7 32 (by decide),
    chunk_sum outputGroups 8 30 (by decide)]
  rfl



theorem actualHeadBudget :
    (actualHeadNumerator:ℝ)/(headDen:ℝ) ≤ 7860549 / 10^15 := by
  rw [actualHeadArith]
  have h : (0:ℝ) < (headDen:ℝ) := by norm_num [headDen,commonDenom,scaleNat,headWeightDenom]
  rw [div_le_div_iff₀ h (by norm_num : (0:ℝ) < 10^15)]
  exact_mod_cast headArithTotal

noncomputable section

theorem decodedHeadNorm (tab : Array (ℤ×ℤ)) (r : ℕ) :
    ‖pDecoded (expectedHead tab r) 140 (scaleNat*commonDenom)‖ ≤
      (headRowNumerator tab r:ℝ)/(scaleNat*commonDenom:ℕ) := by
  unfold expectedHead headRowNumerator
  rw [pDecoded_table _ (by simp)]
  simp only [Array.size_ofFn,Nat.cast_sum]
  rw [Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  simp only [Array.getElem?_ofFn,Finset.mem_range.mp hi,dite_true,Option.getD_some]
  rw [norm_single,WeightedScalar.fiberTrivialization_weight]
  change ‖((↑(scaleNat*commonDenom:ℕ):ℂ)⁻¹ * _)‖ * 1 ≤ _
  rw [mul_one,norm_mul,norm_inv,show ‖(↑(scaleNat*commonDenom:ℕ):ℂ)‖ =
    (↑(scaleNat*commonDenom:ℕ):ℝ) by simp,div_eq_mul_inv,mul_comm ((↑(scaleNat*commonDenom:ℕ):ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_add] using norm_gauss_le _ _)
    (by positivity)

private theorem scale_row (d w c s e : ℝ) (hd : d ≠ 0) :
    w*(c/(s*e)) = (d*w*c)/(e*s*d) := by
  by_cases hs : s=0
  · simp [hs]
  by_cases he : e=0
  · simp [he]
  field_simp [hd,hs,he]

theorem roundedHeadAtRaw_norm :
    ‖roundedHeadOperator (compress rawAmbient)‖ ≤ 7860549 / 10^15 := by
  refine le_trans ?_ actualHeadBudget
  rw [sumNorm]
  unfold actualHeadNumerator
  simp only [Nat.cast_sum,Nat.cast_mul]
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  rw [roundedHeadAtRaw i]
  rcases headRowCheck_sound (checkedHeadRow i) with ⟨hre,him⟩
  have he :
      pDecoded (headFormula (sourceGroups[i.val/32]!).2.2 (i.val%32)) 140 (scaleNat*commonDenom) =
        pDecoded (expectedHead (outputFor i) (i.val%32)) 140 (scaleNat*commonDenom) := by
    simp only [pDecoded,pPair,hre,him]
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (realHeadWeight_pos i),
    weightNum_eq]
  refine (mul_le_mul_of_nonneg_left (decodedHeadNorm _ _) (realHeadWeight_pos i).le).trans ?_
  have hD : (headWeightDenom:ℝ) ≠ 0 := by norm_num [headWeightDenom]
  rw [Nat.cast_mul]
  exact (scale_row _ _ (headRowNumerator (outputFor i) (i.val%32):ℝ) _ _ hD).le

theorem roundedHead_raw_norm :
    ‖roundedHead rawAmbient‖ ≤ 7860549 / 10^15 := by
  change ‖expand (roundedHeadOperator (compress rawAmbient))‖ ≤ _
  have h := expand.le_of_opNorm_le norm_expand_le (roundedHeadOperator (compress rawAmbient))
  rw [one_mul] at h
  exact h.trans roundedHeadAtRaw_norm

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
