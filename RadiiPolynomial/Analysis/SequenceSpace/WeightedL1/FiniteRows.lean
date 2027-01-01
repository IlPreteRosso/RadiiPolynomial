import RadiiPolynomial.Analysis.Norm.FiniteRankReturn
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.Diagonal

/-!
# Returns with finitely many exceptional output rows

The exceptional rows may depend on every input coordinate. Their range
contribution lies in a finite-dimensional coordinate subspace.
-/

namespace RadiiPolynomial.lpOneAlg

/-- If a return `A` agrees with an injection `S` outside finitely many output
rows, the usual strict right defect proves `A` injective. There is no
hypothesis that `L` preserves the chosen head. -/
theorem injective_of_tail_eq_of_norm_id_sub_comp_lt_one
    {𝕜 I : Type*} [NontriviallyNormedField 𝕜] {E : I → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [FiberTrivialization 𝕜 I E] [CompleteSpace (lpOneAlg I E)]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {S A : Y →L[𝕜] lpOneAlg I E} {L : lpOneAlg I E →L[𝕜] Y} (H : Finset I)
    (hs : Function.Injective S)
    (hrow : ∀ i ∉ H, ∀ y, toRealSeq (A y) i = toRealSeq (S y) i)
    (h : ‖ContinuousLinearMap.id 𝕜 (lpOneAlg I E) - A.comp L‖ < 1) :
    Function.Injective A := by
  classical
  refine injective_of_finiteRank_sub_of_norm_id_sub_comp_lt_one hs ?_ h
  apply Submodule.finiteDimensional_of_le
    (S₂ := LinearMap.range (headProj (𝕜 := 𝕜) (G := E) H).toLinearMap)
  rintro _ ⟨y, rfl⟩
  refine ⟨A y - S y, ?_⟩
  change headProj H (A y - S y) = A y - S y
  apply ext_toRealSeq
  funext i
  rw [toRealSeq_headProj]
  split
  · rfl
  next hi => rw [toRealSeq_sub, Pi.sub_apply, hrow _ hi, sub_self]

end RadiiPolynomial.lpOneAlg
