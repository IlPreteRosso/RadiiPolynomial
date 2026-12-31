import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.Basis
import Mathlib.Analysis.Normed.Algebra.Basic

/-!
# Multiplication specified by a single row

Write x for the first atom. We prescribe only x Pₙ = (1−cₙ) Pₙ₊₁ + cₙ Pₙ₋₁.
The prescribed left unit is P₀. Natural subtraction truncates at zero, and in normalized
applications c₀ = 0. Uniqueness needs only a nonzero forward coefficient.
Existence and norm estimates are separate questions.

The explicit product avoids a second multiplication instance on the same carrier.
-/

noncomputable section

namespace RadiiPolynomial.Recurrence

open WeightedBasis

/-- Multiplication by the degree-one atom on the n-th input. -/
def generatorColumn (c : ℕ → ℝ) (w : ℕ → ℝ) [PosWeight w] (n : ℕ) : Space w :=
  (1-c n) • atom w (n+1) + c n • atom w (n-1)

/-- A bounded associative product with a left unit and a generator row.
Commutativity and the norm estimate are separate conclusions of exists_product. -/
structure IsProduct (c : ℕ → ℝ) {w : ℕ → ℝ} [PosWeight w]
    (B : Space w →L[ℝ] Space w →L[ℝ] Space w) : Prop where
  unit : ∀ x, B (atom w 0) x = x
  assoc : ∀ x y z, B (B x y) z = B x (B y z)
  gen : ∀ n, B (atom w 1) (atom w n) = generatorColumn c w n

variable {c w : ℕ → ℝ} [PosWeight w]
  {B D : Space w →L[ℝ] Space w →L[ℝ] Space w}

/-- One initial value and a nonzero forward coefficient determine a sequence.
The operation on the right need not be linear or continuous. -/
theorem eq_of_recurrence {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (hr : ∀ n, 1 - c n ≠ 0) (f g : ℕ → Y) (T : Y → Y) (seed : f 0 = g 0)
    (hf : ∀ n, (1-c n) • f (n+1) + c n • f (n-1) = T (f n))
    (hg : ∀ n, (1-c n) • g (n+1) + c n • g (n-1) = T (g n)) (m : ℕ) : f m = g m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => exact seed
    | succ n =>
      have h := (hf n).trans ((congrArg T (ih n (by omega))).trans (hg n).symm)
      rw [ih (n-1) (by omega)] at h
      exact smul_right_injective Y (hr n) (add_right_cancel h)

/-- Two maps out of the completion agree if they agree on the seed and
intertwine the coordinate columns with the same operation. -/
theorem ext_on_generator {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hh : ∀ n, 1 - c n ≠ 0) (F G : Space w →L[ℝ] Y) (T : Y → Y)
    (seed : F (atom w 0) = G (atom w 0))
    (hf : ∀ n, F (generatorColumn c w n) = T (F (atom w n)))
    (hg : ∀ n, G (generatorColumn c w n) = T (G (atom w n))) : F = G := by
  apply ContinuousLinearMap.ext_on dense_span_atom
  rintro _ ⟨m, rfl⟩
  apply eq_of_recurrence hh (fun n => F (atom w n)) (fun n => G (atom w n)) T seed _ _ m
  · simpa only [generatorColumn, map_add, map_smul] using hf
  · simpa only [generatorColumn, map_add, map_smul] using hg

/-- The generator row and the unit determine the bounded associative product. -/
theorem IsProduct.unique (hh : ∀ n, 1 - c n ≠ 0) (hB : IsProduct c B) (hD : IsProduct c D) : B = D := by
  have eq : B (atom w 1) = D (atom w 1) := by
    apply ContinuousLinearMap.ext_on dense_span_atom
    rintro _ ⟨i, rfl⟩
    rw [hB.gen, hD.gen]
  apply ext_on_generator hh B D (fun L => (B (atom w 1)).comp L)
  · ext x
    rw [hB.unit, hD.unit]
  · intro n
    rw [← hB.gen]
    exact ContinuousLinearMap.ext (hB.assoc _ _)
  · intro n
    rw [← hD.gen, eq]
    exact ContinuousLinearMap.ext (hD.assoc _ _)

/-- It suffices to check the unit and products by the generator. Compare
Lasser–Perreiter (2010), Lemma 2.1 for maps between polynomial hypergroups. -/
theorem IsProduct.map_mul_of_generator {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (hh : ∀ n, 1 - c n ≠ 0) (hB : IsProduct c B) (F : Space w →L[ℝ] A)
    (hu : F (atom w 0) = 1)
    (row : ∀ n, F (generatorColumn c w n) = F (atom w 1) * F (atom w n))
    (x y : Space w) : F (B x y) = F x * F y := by
  have intertwine : F.comp (B (atom w 1)) = (ContinuousLinearMap.mul ℝ A (F (atom w 1))).comp F := by
    apply lpOneAlg.continuousLinearMap_ext
    intro n
    change F (B (atom w 1) (atom w n)) = F (atom w 1) * F (atom w n)
    rw [hB.gen, row]
  have hs (x) : F (B (atom w 1) x) = F (atom w 1) * F x := DFunLike.congr_fun intertwine x
  have eq : F.comp (B.flip y) = ((ContinuousLinearMap.mul ℝ A).flip (F y)).comp F := by
    apply ext_on_generator hh _ _ (fun a => F (atom w 1) * a)
    · change F (B (atom w 0) y) = F (atom w 0) * F y
      rw [hB.unit, hu, one_mul]
    · intro n
      change F (B (generatorColumn c w n) y) = F (atom w 1) * F (B (atom w n) y)
      rw [← hB.gen, hB.assoc, hs]
    · intro n
      change F (generatorColumn c w n) * F y = F (atom w 1) * (F (atom w n) * F y)
      rw [row, mul_assoc]
  exact DFunLike.congr_fun eq x

/-- Domination of weights makes the identity on atoms a contractive algebra map. -/
theorem IsProduct.reweight {c w v : ℕ → ℝ} [PosWeight w] [PosWeight v]
    {B : Space w →L[ℝ] Space w →L[ℝ] Space w} {D : Space v →L[ℝ] Space v →L[ℝ] Space v}
    (hh : ∀ n, 1 - c n ≠ 0) (hB : IsProduct c B) (hD : IsProduct c D) (h : ∀ n, v n ≤ w n) :
    ∃ F : Space w →L[ℝ] Space v, ‖F‖ ≤ 1 ∧ (∀ n, F (atom w n) = atom v n) ∧
      (∀ x y, F (B x y) = D (F x) (F y)) := by
  have bound : ∀ n, ‖atom v n‖ ≤ 1 * w n := by
    intro n
    rw [norm_atom, one_mul]
    exact h n
  let F := ofColumns bound
  have atEq : ∀ n, F (atom w n) = atom v n := ofColumns_atom bound
  have col (n : ℕ) : F (generatorColumn c w n) = generatorColumn c v n := by
    simp only [generatorColumn, map_add, map_smul, atEq]
  have gen : F.comp (B (atom w 1)) = (D (atom v 1)).comp F := by
    apply ContinuousLinearMap.ext_on dense_span_atom
    rintro _ ⟨i, rfl⟩
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hB.gen, col, atEq, hD.gen]
  refine ⟨F, norm_ofColumns_le bound zero_le_one, atEq, ?_⟩
  intro x y
  have eq : F.comp (B.flip y) = (D.flip (F y)).comp F := by
    apply ext_on_generator hh _ _ (D (atom v 1))
    · change F (B (atom w 0) y) = D (F (atom w 0)) (F y)
      rw [hB.unit, atEq, hD.unit]
    · intro n
      change F (B (generatorColumn c w n) y) = D (atom v 1) (F (B (atom w n) y))
      rw [← hB.gen, hB.assoc]
      exact DFunLike.congr_fun gen _
    · intro n
      change D (F (generatorColumn c w n)) (F y) = D (atom v 1) (D (F (atom w n)) (F y))
      rw [col, atEq, ← hD.gen, hD.assoc]
  exact DFunLike.congr_fun eq x

end RadiiPolynomial.Recurrence
