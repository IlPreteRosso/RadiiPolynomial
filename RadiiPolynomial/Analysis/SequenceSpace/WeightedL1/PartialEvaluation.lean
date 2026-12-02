import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ProductCarrier
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.Diagonal

/-!
# Algebra-valued partial evaluation on weighted ℓ¹

A unital multiplicative scalar family on the second index gives a continuous algebra
homomorphism sending `e_(m,n)` to `χ n • e_m`. The exact contraction condition is the
column bound `‖χ n‖ * u m ≤ w (m, n)`, with source weight `w` and retained weight `u`.
For a product weight the underlying linear map is `evalSnd`.

The atom formula of a linear slice determines a convergent sum for each retained row.
A retained-coordinate diagonal commutes with partial evaluation. Both results use only
the linear map and its atom formula.
-/

noncomputable section

namespace RadiiPolynomial.lpOneAlg

/-- A weight-bounded scalar family gives a contraction on the product carrier.
Only positivity of the two weights is required for the linear slice. -/
theorem norm_evalSnd_le {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {M N : Type*} [DecidableEq M] (u : M → ℝ) (v : N → ℝ) [PosWeight u] [PosWeight v]
    (χ : N → 𝕜) (hχ : ∀ n, ‖χ n‖ ≤ v n) : ‖evalSnd u v χ hχ‖ ≤ 1 :=
  norm_liftCLM_le _ (evalSnd_bound u v χ hχ) zero_le_one

section Algebra

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [DecidableEq M] [DecidableEq N]
variable (w : M × N → ℝ) (u : M → ℝ) [SubMulWeightBase w] [SubMulWeightBase u]
variable (χ : N → 𝕜) (hχ₀ : χ 0 = 1) (hχadd : ∀ n n', χ (n + n') = χ n * χ n')
variable (hχ : ∀ m n, ‖χ n‖ * u m ≤ w (m, n))

/-- Evaluate the second index at a unital multiplicative scalar family, retaining the first
index. The source weight can depend jointly on the two indices. -/
def evalSndAlg : lpOneAlg (M × N) (WeightedScalar 𝕜 w) →A[𝕜]
    lpOneAlg M (WeightedScalar 𝕜 u) :=
  liftAlgHom (fun p => single p.1 (χ p.2)) 1
    (fun p => by
      simpa only [norm_single, WeightedScalar.fiberTrivialization_weight, one_mul]
        using hχ p.1 p.2)
    (by rw [Prod.fst_zero, Prod.snd_zero, hχ₀, one_eq_single_zero])
    (fun p q => by rw [Prod.fst_add, Prod.snd_add, hχadd, single_mul_single])

/-- On a unit atom, partial evaluation scales the retained atom by the parameter value. -/
@[simp] theorem evalSndAlg_single (m : M) (n : N) :
    evalSndAlg w u χ hχ₀ hχadd hχ (single (m, n) 1) = single m (χ n) :=
  liftAlgHom_single _ _ _ _ _ (m, n)

/-- The series for a partial evaluation, in the original coefficient coordinates. -/
theorem evalSndAlg_apply (x : lpOneAlg (M × N) (WeightedScalar 𝕜 w)) :
    evalSndAlg w u χ hχ₀ hχadd hχ x = ∑' p, toRealSeq x p • single p.1 (χ p.2) :=
  rfl

/-- The column bound gives contractivity. -/
theorem norm_evalSndAlg_apply_le (x : lpOneAlg (M × N) (WeightedScalar 𝕜 w)) :
    ‖evalSndAlg w u χ hχ₀ hχadd hχ x‖ ≤ ‖x‖ :=
  (norm_liftAlgHom_apply_le _ _ _ _ _ x).trans_eq (one_mul _)

end Algebra

section ProductWeight

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [DecidableEq M] [DecidableEq N]
variable (u : M → ℝ) (v : N → ℝ) [SubMulWeightBase u] [SubMulWeightBase v]

/-- On a product weight, the algebra-valued evaluation has the existing linear slice as
its underlying continuous linear map. -/
theorem evalSndAlg_toContinuousLinearMap (χ : N → 𝕜) (hχ₀ : χ 0 = 1)
    (hχadd : ∀ n n', χ (n + n') = χ n * χ n') (hχ : ∀ n, ‖χ n‖ ≤ v n) :
    (evalSndAlg (prodWeight u v) u χ hχ₀ hχadd
      (fun m n => (mul_le_mul_of_nonneg_right (hχ n) (PosWeight.weight_nonneg m)).trans_eq
        (mul_comm _ _))).toContinuousLinearMap = evalSnd u v χ hχ := by
  apply continuousLinearMap_ext
  rintro ⟨m, n⟩
  rw [ContinuousAlgHom.coe_toContinuousLinearMap, evalSndAlg_single, evalSnd_single]

end ProductWeight

section Linear

variable {𝕜 : Type*} [NormedField 𝕜]
variable {M N : Type*} [DecidableEq M] [DecidableEq N]
variable {w : M × N → ℝ} {u : M → ℝ} [PosWeight w] [PosWeight u]

/-- The atom formula of a bounded linear slice reads a retained coefficient as a
convergent sum over the evaluated index, including when the source weight is joint. -/
theorem hasSum_row_of_evalSnd_single (χ : N → 𝕜)
    (L : lpOneAlg (M × N) (WeightedScalar 𝕜 w) →L[𝕜] lpOneAlg M (WeightedScalar 𝕜 u))
    (hL : ∀ m n, L (single (m, n) 1) = single m (χ n))
    (x : lpOneAlg (M × N) (WeightedScalar 𝕜 w)) (m : M) :
    HasSum (fun n => toRealSeq x (m, n) * χ n) (toRealSeq (L x) m) := by
  let row : N → M × N := fun n => (m, n)
  have hinj : Function.Injective row := fun _ _ h => congrArg Prod.snd h
  let read := (coeffCLM m).comp L
  have hoff (p : M × N) (hp : p ∉ Set.range row) :
      read (single p (toRealSeq x p)) = 0 := by
    rcases p with ⟨k, n⟩
    have hk : m ≠ k := fun e => hp ⟨n, Prod.ext e rfl⟩
    change ((coeffCLM m).comp L) (single (k, n) (toRealSeq x (k, n))) = 0
    rw [single_smul, map_smul, ContinuousLinearMap.comp_apply, hL,
      coeffCLM_apply, toRealSeq_single, ite_eq_right hk, smul_zero]
  refine ((hinj.hasSum_iff hoff).mpr (hasSum_single_mapCLM read x)).congr_fun ?_
  intro n
  change _ = ((coeffCLM m).comp L) (single (m, n) (toRealSeq x (m, n)))
  rw [single_smul, map_smul, ContinuousLinearMap.comp_apply, hL,
    coeffCLM_apply, toRealSeq_single, ite_eq_left rfl, smul_eq_mul]

/-- A linear slice with the partial evaluation atom formula commutes with any bounded
diagonal whose source symbol depends only on the retained index. -/
theorem comp_fstDiag_eq_of_evalSnd_single (χ : N → 𝕜)
    (L : lpOneAlg (M × N) (WeightedScalar 𝕜 w) →L[𝕜] lpOneAlg M (WeightedScalar 𝕜 u))
    (hL : ∀ m n, L (single (m, n) 1) = single m (χ n))
    (r : M → 𝕜) (C : ℝ) (hr : ∀ m, ‖r m‖ ≤ C) :
    L.comp (diagCLM (fun p : M × N => r p.1) C (fun p => hr p.1))
      = (diagCLM r C hr).comp L := by
  apply continuousLinearMap_ext
  rintro ⟨m, n⟩
  simp only [ContinuousLinearMap.comp_apply, diagCLM_single, mul_one, hL]
  rw [single_smul (m, n), map_smul, hL, single_smul m, smul_smul, ← single_smul]

end Linear

end RadiiPolynomial.lpOneAlg

end
