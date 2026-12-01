import RadiiPolynomial.Examples.Marchal.Proof.Center.CenterData
import RadiiPolynomial.Examples.Marchal.Proof.Center.CenterModel
import RadiiPolynomial.Examples.Marchal.Proof.Family.SymmetrySpace

/-! The regenerated centre as an element of the closed coefficient state,
with its actual boxed data and marked reflection sectors. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open RadiiPolynomial.PackedPolynomial.Rectangular
open scoped ENNReal

noncomputable section

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1 : ℝ) ≤ 11/10
  norm_num⟩

instance (i : Fin 10) (k : ℤ) : Decidable (allowedMode i k) := by
  unfold allowedMode
  split_ifs <;> infer_instance

def cPairNeg (a : ℤ×ℤ) : ℤ×ℤ := (-a.1,-a.2)

private theorem insideCenterSymmetries :
    ∀ (i : Fin 10) (k : Fin 141) (n : Fin 41),
      let p : ℤ := (k.val:ℤ)-70
      let q : ℤ := (n.val:ℤ)-20
      center i.val p (-q) = center i.val p q ∧
      (i ≠ 9 → center i.val (-p) q =
        (if i = 4 ∨ i = 6 ∨ i = 8 then cPairNeg (center i.val p q) else center i.val p q)) ∧
      (¬allowedMode i p → center i.val p q = (0,0)) := by native_decide

theorem coeff_data_symmetry (i : Fin 10) {p : ℤ×ℤ} (h : indexed 70 20 p) :
    center i.val p.1 (-p.2) = center i.val p.1 p.2 ∧
    (i ≠ 9 → center i.val (-p.1) p.2 =
      (if i = 4 ∨ i = 6 ∨ i = 8 then cPairNeg (center i.val p.1 p.2)
       else center i.val p.1 p.2)) ∧
    (¬allowedMode i p.1 → center i.val p.1 p.2 = (0,0)) := by
  have h' : (-70 ≤ p.1 ∧ p.1 ≤ 70) ∧ (-20 ≤ p.2 ∧ p.2 ≤ 20) := h
  let k : Fin 141 := ⟨(p.1+70).toNat, by omega⟩
  let n : Fin 41 := ⟨(p.2+20).toNat, by omega⟩
  have hk : (k.val:ℤ)-70 = p.1 := by dsimp [k]; omega
  have hn : (n.val:ℤ)-20 = p.2 := by dsimp [n]; omega
  simpa only [hk,hn] using insideCenterSymmetries i k n

theorem regenerated_mem : regeneratedAmbient ∈ stateSubmodule := by
  simp only [stateSubmodule,Submodule.mem_inf,Submodule.mem_iInf,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i p
    unfold parameterReflectionDefect
    change toRealSeq (regenerated i) (p.1,-p.2) - toRealSeq (regenerated i) p = 0
    simp only [regenerated_coeff]
    have hh : indexed 70 20 (p.1,-p.2) ↔ indexed 70 20 p := by
      unfold indexed
      dsimp
      omega
    rw [if_congr hh rfl rfl]
    split_ifs with h
    · simp [nominal,(coeff_data_symmetry i h).1]
    · simp
  · intro i p
    unfold timeReflectionDefect
    split_ifs with h9
    · rfl
    change toRealSeq (regenerated i) (-p.1,p.2) -
       reflectionSign i * toRealSeq (regenerated i) p = 0
    simp only [regenerated_coeff]
    have hh : indexed 70 20 (-p.1,p.2) ↔ indexed 70 20 p := by
      unfold indexed
      dsimp
      omega
    rw [if_congr hh rfl rfl]
    split_ifs with h
    · have hp := (coeff_data_symmetry i h).2.1 h9
      unfold nominal reflectionSign
      simp only [hp]
      split_ifs with hs
      · simp [cPairNeg,gauss]
        ring
      · simp
    · simp
  · intro i p
    unfold supportDefect
    split_ifs with hmode
    · rfl
    change toRealSeq (regenerated i) p = 0
    rw [regenerated_coeff]
    split_ifs with h
    · simp [nominal,(coeff_data_symmetry i h).2.2 hmode,gauss]
    · rfl

def regeneratedCenter : RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry.State :=
  ⟨regeneratedAmbient,regenerated_mem⟩

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
