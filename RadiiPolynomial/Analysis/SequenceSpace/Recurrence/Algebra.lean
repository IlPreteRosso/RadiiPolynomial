import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Families

/-!
# The Banach algebra of a chosen recurrence product

The underlying weighted space can also carry Cauchy convolution. Tagging a series
by its model makes generic algebra operations use the selected product, even when
the weight admits both. The coefficient identification is a linear isometry.
-/

noncomputable section

namespace RadiiPolynomial.Recurrence

open WeightedBasis

/-- A commutative product of norm at most one with the given recurrence row. -/
structure Model (c w : ℕ → ℝ) [PosWeight w] where
  mul : Space w →L[ℝ] Space w →L[ℝ] Space w
  isProduct : IsProduct c mul
  comm : ∀ x y, mul x y = mul y x
  norm_le : ‖mul‖ ≤ 1

namespace Model

variable {w c : ℕ → ℝ} [PosWeight w]

/-- An absolute estimate on the forced finite columns suffices at arbitrary
positive weights. No sign test is required. -/
def ofColumnBound (c : ℕ → ℝ) (h0 : c 0 = 0) (hc : ∀ i, 1 - c i ≠ 0)
    (price : ColumnBound c w 1) : Model c w :=
  Classical.choice (by
    obtain ⟨B, ⟨hB, comm, bound⟩, _⟩ := (product_bound_iff h0 hc).mpr price
    exact ⟨⟨B, hB, comm, bound⟩⟩)

/-- A sign proof uses degree support and the two weight inequalities to bound all columns. -/
def ofNonnegative (c : ℕ → ℝ) (h0 : c 0 = 0) (hc : ∀ i, 1 - c i ≠ 0)
    (hn : Linearization.Nonnegative c)
    (hw : Monotone w) (hm : ∀ i j, w (i+j) ≤ w i*w j) : Model c w :=
  ofColumnBound c h0 hc (hn.columnBound hc hw hm)

/-- At unit weight the signed mass of each column is one. Contractivity
therefore prohibits any negative coefficient. -/
theorem unit_iff_nonnegative (c : ℕ → ℝ) (h0 : c 0 = 0) (hc : ∀ i, 1 - c i ≠ 0) :
    Nonempty (Model c unitWeight) ↔ Linearization.Nonnegative c := by
  constructor
  · rintro ⟨M⟩ i j k
    have h := hasSum_abs_coeff (M.mul (atom unitWeight i) (atom unitWeight j))
    simp only [M.isProduct.coeff_atom h0 hc, unitWeight, mul_one] at h
    have hd := h.sub (Linearization.coeff_mass_support c hc i j).1
    have hle := le_hasSum hd k (fun n _ => sub_nonneg.mpr (le_abs_self _))
    change |Linearization.coeff c i j k| - Linearization.coeff c i j k ≤ _ at hle
    have bound := M.mul.le_opNorm₂ (atom unitWeight i) (atom unitWeight j)
    simp only [norm_atom, unitWeight, mul_one] at bound
    linarith [M.norm_le, abs_nonneg (Linearization.coeff c i j k)]
  · intro hn
    exact ⟨ofNonnegative c h0 hc hn monotone_const (by intros; norm_num [unitWeight])⟩

/-- Construct the algebra data from the row and two weight inequalities. -/
def ofRow (c : ℕ → ℝ) (h0 : c 0 = 0) (mono : Monotone c) (hh : ∀ n, c n ≤ 1/2)
    (hw : Monotone w) (hm : ∀ i j, w (i+j) ≤ w i * w j) : Model c w :=
  Classical.choice (by
    obtain ⟨B, hB, _, comm, price, _⟩ := exists_product c h0 mono hh hw hm
    exact ⟨⟨B, hB, comm, price⟩⟩)

/-- For a geometric weight the radius condition supplies the weight inequalities. -/
def geometric (c : ℕ → ℝ) {ν : ℝ} (h0 : c 0 = 0) (mono : Monotone c)
    (hh : ∀ n, c n ≤ 1/2) (hv : 1 ≤ ν) (hw : ∀ n, w n = ν^n) : Model c w :=
  Classical.choice (by
    obtain ⟨B, hB, comm, price⟩ := geometric_product c h0 mono hh hv hw
    exact ⟨⟨B, hB, comm, price⟩⟩)

/-- Coefficient vectors with multiplication determined by the selected model. -/
@[ext]
structure Series (M : Model c w) where
  raw : Space w

variable {M : Model c w}

instance : Zero M.Series := ⟨⟨0⟩⟩
instance : Add M.Series := ⟨fun x y => ⟨x.raw + y.raw⟩⟩
instance : Neg M.Series := ⟨fun x => ⟨-x.raw⟩⟩
instance : Sub M.Series := ⟨fun x y => ⟨x.raw - y.raw⟩⟩
instance : SMul ℕ M.Series := ⟨fun n x => ⟨n • x.raw⟩⟩
instance : SMul ℤ M.Series := ⟨fun z x => ⟨z • x.raw⟩⟩
instance : SMul ℝ M.Series := ⟨fun r x => ⟨r • x.raw⟩⟩

private theorem raw_injective : Function.Injective (Series.raw (M := M)) :=
  fun _ _ h => Series.ext h

instance : AddCommGroup M.Series :=
  raw_injective.addCommGroup Series.raw rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private def rawAddHom (M : Model c w) : M.Series →+ Space w where
  toFun := Series.raw
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module ℝ M.Series :=
  Function.Injective.module ℝ (rawAddHom M) raw_injective (fun _ _ => rfl)

instance : NormedAddCommGroup M.Series :=
  NormedAddCommGroup.induced M.Series (Space w) (rawAddHom M) raw_injective

instance : NormedSpace ℝ M.Series where
  norm_smul_le r x := norm_smul_le r x.raw

/-- Forget the product, preserving all coefficients and the weighted norm. -/
def rawEquiv (M : Model c w) : M.Series ≃ₗᵢ[ℝ] Space w where
  toFun := Series.raw
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

instance : CompleteSpace M.Series :=
  (completeSpace_congr (e := (rawEquiv M).toLinearEquiv.toEquiv)
    (rawEquiv M).isometry.isUniformEmbedding).mpr inferInstance

/-- The series supported at a single mode, with coefficient one. -/
def basis (M : Model c w) (n : ℕ) : M.Series := ⟨atom w n⟩

@[simp] theorem raw_basis (M : Model c w) (n : ℕ) : (M.basis n).raw = atom w n := rfl

@[simp] theorem norm_basis (M : Model c w) (n : ℕ) : ‖M.basis n‖ = w n :=
  norm_atom n

instance : One M.Series := ⟨M.basis 0⟩
instance : Mul M.Series := ⟨fun x y => ⟨M.mul x.raw y.raw⟩⟩

@[simp] theorem raw_one (M : Model c w) : (1 : M.Series).raw = atom w 0 := rfl

@[simp] theorem raw_mul (x y : M.Series) : (x * y).raw = M.mul x.raw y.raw := rfl

/-- The zeroth basis vector is the multiplicative identity. -/
@[simp] theorem basis_zero (M : Model c w) : M.basis 0 = 1 := rfl

/-- Compute a product by the generator in the chosen algebra. -/
theorem generator_mul_basis (M : Model c w) (n : ℕ) :
    M.basis 1 * M.basis n = (1 - c n) • M.basis (n+1) + c n • M.basis (n-1) :=
  Series.ext (M.isProduct.gen n)

instance : CommRing M.Series where
  mul_assoc x y z := Series.ext (M.isProduct.assoc x.raw y.raw z.raw)
  one_mul x := Series.ext (M.isProduct.unit x.raw)
  mul_one x := Series.ext ((M.comm x.raw (atom w 0)).trans (M.isProduct.unit x.raw))
  left_distrib x y z := Series.ext (map_add (M.mul x.raw) y.raw z.raw)
  right_distrib x y z := Series.ext (by
    change M.mul (x.raw + y.raw) z.raw = M.mul x.raw z.raw + M.mul y.raw z.raw
    rw [map_add, _root_.add_apply])
  zero_mul x := Series.ext (by change M.mul 0 x.raw = 0; rw [map_zero]; rfl)
  mul_zero x := Series.ext (map_zero (M.mul x.raw))
  mul_comm x y := Series.ext (M.comm x.raw y.raw)
  natCast n := ⟨(n : ℝ) • atom w 0⟩
  natCast_zero := Series.ext (by change (0 : ℝ) • atom w 0 = 0; simp)
  natCast_succ n := Series.ext (by
    change ((n + 1 : ℕ) : ℝ) • atom w 0 = (n : ℝ) • atom w 0 + atom w 0
    push_cast; rw [add_smul, one_smul])
  intCast z := ⟨(z : ℝ) • atom w 0⟩
  intCast_ofNat n := Series.ext (by
    change ((n : ℤ) : ℝ) • atom w 0 = (n : ℝ) • atom w 0
    simp)
  intCast_negSucc n := Series.ext (by
    change ((Int.negSucc n : ℤ) : ℝ) • atom w 0 = -(((n + 1 : ℕ) : ℝ) • atom w 0)
    rw [Int.cast_negSucc, neg_smul])

instance : NormedCommRing M.Series :=
  { (inferInstance : NormedAddCommGroup M.Series),
    (inferInstance : CommRing M.Series) with
    mul_comm := mul_comm
    norm_mul_le := fun x y => by
      have hx := M.mul.le_of_opNorm_le M.norm_le x.raw
      rw [one_mul] at hx
      exact (M.mul x.raw).le_of_opNorm_le hx y.raw }

instance : Algebra ℝ M.Series :=
  Algebra.ofModule
    (fun r x y => Series.ext (by
      change M.mul (r • x.raw) y.raw = r • M.mul x.raw y.raw
      rw [map_smul, _root_.smul_apply]))
    (fun r x y => Series.ext (map_smul (M.mul x.raw) r y.raw))

instance : NormedAlgebra ℝ M.Series where
  toAlgebra := inferInstance
  norm_smul_le r x := norm_smul_le r x.raw

instance [NormalizedWeight w] : NormOneClass M.Series where
  norm_one := (M.norm_basis 0).trans NormalizedWeight.weight_zero

end Model

end RadiiPolynomial.Recurrence
