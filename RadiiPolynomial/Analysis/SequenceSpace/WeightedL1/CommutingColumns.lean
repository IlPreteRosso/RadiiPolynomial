import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.Basis

/-!
# A product from commuting atom operators

The seed identifies operators with their first columns. This is the cyclic
representation argument for multiplication, here specialized to bounded
columns on weighted real series. Compare Herrero–Lambert (1973), proof of
Theorem 3, p. 232, for strictly cyclic operator algebras.
-/

noncomputable section

namespace RadiiPolynomial.WeightedBasis

/-- Given the operators of multiplication by the atoms, check only their
action on the proposed unit and pairwise commutation. Density forces all
three algebra identities for the bounded extension. -/
theorem product_of_commuting_columns {I : Type*} [DecidableEq I]
    {w : I → ℝ} [PosWeight w] {u : Space w} {A : I → Space w →L[ℝ] Space w}
    (seed : ∀ i, A i u = atom w i) (comm : ∀ i j, Commute (A i) (A j))
    {B : Space w →L[ℝ] Space w →L[ℝ] Space w} (col : ∀ i, B (atom w i) = A i) :
    (∀ x, B u x = x) ∧ (∀ x y, B x y = B y x) ∧
      (∀ x y z, B (B x y) z = B x (B y z)) := by
  have right : B.flip u = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext_on dense_span_atom
    rintro _ ⟨i, rfl⟩
    rw [ContinuousLinearMap.flip_apply, col, seed]; rfl
  have sym : B = B.flip := by
    apply lpOneAlg.bilinear_ext
    intro i j
    change B (atom w i) (atom w j) = B (atom w j) (atom w i)
    rw [col, col, ← seed, ← seed]
    exact DFunLike.congr_fun (comm i j).eq u
  have swap (x y : Space w) : B x y = B y x :=
    DFunLike.congr_fun (DFunLike.congr_fun sym x) y
  refine ⟨fun x => (swap u x).trans (DFunLike.congr_fun right x), swap, ?_⟩
  have extend (T : Space w →L[ℝ] Space w) (h : ∀ i, Commute T (A i))
      (x : Space w) : Commute T (B x) := by
    change T * B x = B x * T
    ext y
    have eq : T.comp (B.flip y) = B.flip (T y) := by
      apply ContinuousLinearMap.ext_on dense_span_atom
      rintro _ ⟨i, rfl⟩
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.flip_apply, col]
      exact DFunLike.congr_fun (h i).eq y
    exact DFunLike.congr_fun eq x
  intro x y z
  have hz (i : I) := (extend _ (comm i) z).symm
  have h : B z (B x y) = B x (B z y) := DFunLike.congr_fun (extend _ hz x).eq y
  rw [swap _ z, h, swap z y]

end RadiiPolynomial.WeightedBasis
