import RadiiPolynomial.Algebra.Polynomial.Legendre.Map
import RadiiPolynomial.Analysis.SequenceSpace.Legendre.FiniteData

/-!
# Continuous algebra maps out of real Legendre series

The image of the degree-one atom determines every column by Bonnet's recurrence.
A column bound gives the continuous linear extension by weighted ℓ¹ synthesis.
To obtain multiplicativity we first intertwine left multiplication by the generator,
then by every atom, and finally by every series. The target need not commute.

Compare Lasser–Perreiter (2010), §2, Lemma 2.1 and Theorem 2.2
(doi:10.15352/bjma/1297117237), for the generator test and bounded connection
columns between polynomial hypergroups. Here the source weight enters the
column test explicitly, and the target may be any complete real normed algebra.
-/

noncomputable section
namespace RadiiPolynomial.Legendre.Series

open lpOneAlg

section
variable {A B : Type*} [NormedRing A] [NormedRing B]
  [NormedAlgebra ℝ A] [NormedAlgebra ℝ B] [Module ℚ A] [Module ℚ B]

private theorem generator_column (L : A →L[ℝ] B) (a : A) (b : B)
    (h : ∀ k, L (evalRecurrence a k) = evalRecurrence b k) (n : ℕ) :
    L (a * evalRecurrence a n) = b * evalRecurrence b n := by
  cases n with
  | zero =>
    simp only [evalRecurrence, mul_one]
    exact h 1
  | succ n =>
    have e := h (n+2)
    rw [evalRecurrence, evalRecurrence, map_rat_smul, map_sub, map_rat_smul, map_rat_smul, h n] at e
    have hc := smul_right_injective (M := B) (show ((n+2 : ℚ)⁻¹) ≠ 0 by positivity) e
    exact smul_right_injective (M := B) (show 2 * (n+1 : ℚ) + 1 ≠ 0 by positivity)
      (sub_left_inj.mp hc)

private theorem intertwine (L : A →L[ℝ] B) (a : A) (b : B)
    (hl : ∀ z, L (a * z) = b * L z) (y : A) (n : ℕ) :
    L (evalRecurrence a n * y) = evalRecurrence b n * L y := by
  induction n using Nat.twoStepInduction with
  | zero => simp [evalRecurrence]
  | one => exact hl y
  | more n ih ih' =>
    rw [evalRecurrence, evalRecurrence]
    simp only [← Rat.cast_smul_eq_qsmul ℝ, smul_mul_assoc, sub_mul, mul_assoc,
      map_smul, map_sub, hl, ih, ih']

end

variable {w : ℕ → ℝ} [PosWeight w]

/-- Each unit coefficient vector costs exactly its weight. -/
theorem norm_atom_eq (k : ℕ) : ‖(atom k : Series ℝ w)‖ = w k := by
  rw [norm_eq_tsum, tsum_eq_single k]
  · simp
  · intro j hj
    simp [hj]

variable [GauntWeight w] [WeightFloor w]

private abbrev qModule : Module ℚ (Series ℝ w) := Module.compHom (Series ℝ w) (algebraMap ℚ ℝ)

attribute [local instance] qModule

private theorem atom_poly (n : ℕ) :
    (atom n : Series ℝ w) = evalRecurrence (atom 1) n := by
  apply evaluate_ext
  intro t ht
  rw [map_evalRecurrence, evaluate_atom, evaluate_atom]
  rfl

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [Module ℚ B]

/-- A map sends every atom to the corresponding Legendre value at its generator. -/
theorem map_atom (f : Series ℝ w →A[ℝ] B) (n : ℕ) :
    f (atom n) = evalRecurrence (f (atom 1)) n := by
  rw [atom_poly n, map_evalRecurrence]

private theorem lin_ext {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f h : Series ℝ w →L[ℝ] Z} (e : ∀ i, f (atom i) = h (atom i)) : f = h := by
  let T := (carrierIso (K := ℝ) (w := w)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have eq : f.comp T = h.comp T := lpOneAlg.continuousLinearMap_ext (fun n => e n)
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun eq x.toCarrier

omit [Module ℚ B] in
/-- Continuous algebra maps are determined by the degree-one atom. -/
theorem hom_ext {f h : Series ℝ w →A[ℝ] B} (e : f (atom 1) = h (atom 1)) :
    f = h := by
  let : Module ℚ B := Module.compHom B (algebraMap ℚ ℝ)
  have eq : f.toContinuousLinearMap = h.toContinuousLinearMap :=
    lin_ext fun i => (map_atom f i).trans (by rw [e, ← map_atom h i]; rfl)
  exact ContinuousAlgHom.ext fun x => DFunLike.congr_fun eq x

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [Module ℚ A]

private def mult (U : Type*) [NormedRing U] [NormedAlgebra ℝ U] : U →L[ℝ] U →L[ℝ] U :=
  ContinuousLinearMap.mul ℝ U

/-- Linear extension is already multiplicative if it sends the basis vectors to
successive Legendre values. The generator recurrence determines the product. -/
private theorem mul_of_columns (L : Series ℝ w →L[ℝ] A) (g : A)
    (h : ∀ i, L (atom i) = evalRecurrence g i) (x y : Series ℝ w) :
    L (x * y) = L x * L y := by
  have hc (i : ℕ) : L (evalRecurrence (atom 1) i) = evalRecurrence g i := by
    rw [← atom_poly, h]
  have eq : L.comp (mult (Series ℝ w) (atom 1)) = (mult A g).comp L := by
    apply lin_ext
    intro i
    change L (atom 1 * atom i) = g * L (atom i)
    rw [atom_poly i, hc]
    exact generator_column L _ g hc i
  have hs : ∀ z, L (atom 1 * z) = g * L z := fun z => DFunLike.congr_fun eq z
  have eq' : L.comp ((mult (Series ℝ w)).flip y) = ((mult A).flip (L y)).comp L := by
    apply lin_ext
    intro i
    change L (atom i * y) = L (atom i) * L y
    rw [atom_poly i, hc]
    exact intertwine L _ g hs y i
  exact DFunLike.congr_fun eq' x

section
variable [CompleteSpace A] (w : ℕ → ℝ) [PosWeight w] [GauntWeight w] [WeightFloor w]
    (g : A) (C : ℝ) (h : ∀ i, ‖evalRecurrence g i‖ ≤ C * w i)

private def linear : Series ℝ w →L[ℝ] A :=
  (liftCLM (E := WeightedScalar ℝ w) (evalRecurrence g) C
    (by intro i; rw [WeightedScalar.fiberTrivialization_weight]; exact h i)).comp
      carrierIso.toContinuousLinearEquiv.toContinuousLinearMap

private theorem linear_atom (i : ℕ) :
    linear w g C h (atom i) = evalRecurrence g i := by
  simp only [linear, ContinuousLinearMap.comp_apply]
  change liftCLM (E := WeightedScalar ℝ w) (evalRecurrence g) C _ (single i (1 : ℝ)) = _
  rw [liftCLM_single, one_smul]

/-- The continuous real algebra map with prescribed generator and bounded columns. -/
def realize : Series ℝ w →A[ℝ] A where
  toAlgHom := AlgHom.ofLinearMap (linear w g C h).toLinearMap
    (linear_atom w g C h 0) (mul_of_columns (linear w g C h) g (linear_atom w g C h))
  cont := (linear w g C h).continuous

/-- Evaluate one atom under the continuous extension. -/
@[simp] theorem realize_atom (i : ℕ) : realize w g C h (atom i) = evalRecurrence g i :=
  linear_atom w g C h i

/-- The prescribed element is the image of the degree-one atom. -/
theorem realize_generator : realize w g C h (atom 1) = g := realize_atom w g C h 1

/-- The same constant bounds the complete extension. -/
theorem norm_realize_le (x : Series ℝ w) : ‖realize w g C h x‖ ≤ C * ‖x‖ :=
  norm_liftCLM_apply_le (E := WeightedScalar ℝ w) (evalRecurrence g) C
    (by intro i; rw [WeightedScalar.fiberTrivialization_weight]; exact h i) x.toCarrier
end

/-- A generator image admits a unique map with bound `C` exactly when each
recurrence value has norm at most `C` times the source weight. -/
theorem admits_iff [CompleteSpace A] (g : A) (C : ℝ) :
    (∃! f : Series ℝ w →A[ℝ] A, f (atom 1) = g ∧ ∀ x, ‖f x‖ ≤ C * ‖x‖) ↔
      ∀ i, ‖evalRecurrence g i‖ ≤ C * w i := by
  constructor
  · rintro ⟨f, ⟨hg, hc⟩, _⟩ i
    have h := hc (atom i)
    rw [map_atom, hg, norm_atom_eq] at h
    exact h
  · intro h
    exact ⟨realize w g C h, ⟨realize_generator w g C h, norm_realize_le w g C h⟩,
      fun _ e => hom_ext (e.1.trans (realize_generator w g C h).symm)⟩

omit [Module ℚ A] in
/-- Two routes agree everywhere as soon as they agree on the generator. -/
theorem observe {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (e : A →A[ℝ] B) (f : Series ℝ w →A[ℝ] A) (h : Series ℝ w →A[ℝ] B)
    (hgen : e (f (atom 1)) = h (atom 1)) (x : Series ℝ w) :
    e (f x) = h x := by
  have heq : e.comp f = h := hom_ext hgen
  exact DFunLike.congr_fun heq x

omit [Module ℚ A] in
/-- A real observation that reads the generator as `t` evaluates the entire series at `t`. -/
theorem observe_real (e : A →A[ℝ] ℝ) (f : Series ℝ w →A[ℝ] A)
    (t : ℝ) (ht : |t| ≤ 1) (h : e (f (atom 1)) = t) (x : Series ℝ w) :
    e (f x) = evaluate t ht x := by
  refine observe e f (evaluate t ht) ?_ x
  rw [h, evaluate_atom]
  rfl

/-- A rational coefficient row can be evaluated directly at the image of the generator. -/
theorem map_row (f : Series ℝ w →A[ℝ] A) (v : DegreeRow) :
    f (decode v) = v.decode (evalRecurrence (f (atom 1))) := by
  simp only [decode, DegreeRow.decode, FiniteSynthesis.eval, map_sum, map_smul]
  exact Finset.sum_congr rfl (fun i _ => congrArg _ (map_atom f i))

end RadiiPolynomial.Legendre.Series
