import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Noetherian.Orzech

/-!
# Injectivity of a finite-rank change to a return

On a complete state space, `‖I - A L‖ < 1` gives surjectivity of `A`.
The radii-polynomial method also needs injectivity to recover the original equation.
A finite-rank difference from an injection suffices. The argument applies
even when the state and the residual carry different norms.
-/

namespace RadiiPolynomial

open LinearMap

/-- A surjective finite-rank perturbation of an injection is injective.
Both maps take the preimage of the perturbation range into that range.
Apply Orzech's theorem there, where the comparison map is injective and
the perturbed map is surjective. -/
private theorem injective_of_surjective_of_finiteRank_sub {𝕜 X Y : Type*} [DivisionRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
    {S A : Y →ₗ[𝕜] X} (hs : Function.Injective S)
    (hfin : FiniteDimensional 𝕜 (range (A - S))) (ha : Function.Surjective A) :
    Function.Injective A := by
  let V := range (A - S)
  let U := V.comap A
  let s : U →ₗ[𝕜] V := (S.domRestrict U).codRestrict V (by
    intro y
    have hd : A y - S y ∈ V := ⟨y, rfl⟩
    have hy : A y ∈ V := y.property
    change S y ∈ V
    simpa only [sub_sub_cancel] using V.sub_mem hy hd)
  let a : U →ₗ[𝕜] V := (A.domRestrict U).codRestrict V (fun y => y.property)
  have hi : Function.Injective s := fun _ _ e => Subtype.ext (hs (congrArg Subtype.val e))
  have ho : Function.Surjective a := by
    intro v
    obtain ⟨y, hy⟩ := ha v
    exact ⟨⟨y, show A y ∈ V from hy.symm ▸ v.property⟩, Subtype.ext hy⟩
  have hu := OrzechProperty.injective_of_surjective_of_injective s a hi ho
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  have mem : A y ∈ V := by rw [hy]; exact V.zero_mem
  exact congrArg Subtype.val (hu (a₁ := ⟨y, mem⟩) (a₂ := 0)
    (Subtype.ext (hy.trans (map_zero A).symm)))

/-- A strict right defect suffices for detection if the return `A` differs
from an injection `S` by finite rank. Only the state space `X` needs
completeness. In fact `A` is then bijective with bounded inverse
`L (A L)⁻¹`, so the hypotheses force the two spaces to be isomorphic.
There is no assumption on the size of the change. -/
theorem injective_of_finiteRank_sub_of_norm_id_sub_comp_lt_one {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {S A : Y →L[𝕜] X} {L : X →L[𝕜] Y} (hs : Function.Injective S)
    (hfin : FiniteDimensional 𝕜 (range (A - S).toLinearMap))
    (h : ‖ContinuousLinearMap.id 𝕜 X - A.comp L‖ < 1) : Function.Injective A := by
  refine injective_of_surjective_of_finiteRank_sub (S := S.toLinearMap)
    (A := A.toLinearMap) hs hfin ?_
  have hu : IsUnit (A.comp L) := by
    change ‖(1 : X →L[𝕜] X) - A.comp L‖ < 1 at h
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h
  obtain ⟨u, hu⟩ := hu
  intro x
  refine ⟨L ((↑(u⁻¹) : X →L[𝕜] X) x), ?_⟩
  change A.comp L _ = x
  rw [← hu]
  exact DFunLike.congr_fun (Units.mul_inv u) x

end RadiiPolynomial
