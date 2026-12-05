import RadiiPolynomial.Core.Theorem

/-!
# The box theorem

For a finite index type `ι` of components and real normed spaces `X i`, the box of centre `x̄`
and radii `r` is `box x̄ r = {x | ∀ i, ‖x i - x̄ i‖ ≤ r i}`, the product of the closed balls
`B̄(x̄ i, r i)`. A continuous linear map `D : (∀ i, X i) →L[ℝ] ∀ i, Y i` has the blocks
`blk D i j = proj i ∘ D ∘ single j : X j →L[ℝ] Y i`, and `‖(D h) i‖ ≤ ∑ j, ‖blk D i j‖ ‖h j‖`.

Let `T : (∀ i, X i) → ∀ i, X i` have the derivative `DT x` within the box at every point `x` of
the box, let `y i ≥ ‖T x̄ i - x̄ i‖` and `K i j ≥ ‖blk (DT x) i j‖` for all `x` in the box. The
mean value inequality on the segments of the convex box gives the componentwise displacement
`‖T x i - T x' i‖ ≤ ∑ j, K i j ‖x j - x' j‖` (`norm_sub_apply_le_sum_blk`). The invariance of
the box and the contraction are separate conditions:

* if `T` maps the box into itself and `K η < η` (componentwise) for a weight `η` with
  `0 < η i`, then `T` is a contraction of the box in the metric `max_i ‖x i - x' i‖ / η i`, with
  constant `q < 1`, `(K η) i ≤ q η i`, and has exactly one fixed point in the box
  (`box_fixedPoint_of_mapsTo`); nothing ties `η` to `r`;
* `y + K r ≤ r` (componentwise) makes the box invariant under `T` (`mapsTo_box_of_sum_le`), and
  with `η = r` the two conditions `y + K r ≤ r`, `K r < r` give `box_fixedPoint`.

For `f : (∀ i, X i) → ∀ i, Y i` and an injective `A : (∀ i, Y i) →L[ℝ] ∀ i, X i`, applied to
`T x = x - A (f x)` these give exactly one zero of `f` in the box (`box_zero_of_mapsTo`,
`box_zero`). The invariance can come from a bound of the value of `f` rather than of its
derivative, as in `box_zero_of_blockPoly_remainder`.

The two hypotheses are componentwise. Together they do not imply the scalar condition
`Y₀ + Z < 1` of `general_fixed_point_theorem_local` in the norm `max_i ‖h i‖ / r i`, which
bounds the residual and the derivative by their maxima separately: for `T (x₁, x₂) =
(9/10, (9/10) x₁)` on the unit box of `ℝ × ℝ`, `y + K r = (9/10, 9/10)` and `K r = (0, 9/10)`,
while `Y₀ + Z = 9/10 + 9/10`. The conclusion is uniqueness in the closed box;
weak invariance gives neither a fixed point in the interior nor the invertibility of a
derivative.

## Published statements

A fixed-point theorem on a product of Banach spaces with a vector of radii is Theorem 2.12 of
J. B. van den Berg, M. Breden, R. Sheombarsing, *Validated integration of semilinear parabolic
PDEs*, Numer. Math. 156 (2024). It has, as the theorems here, one residual bound per component,
a weight `η > 0` of the contraction that is free of `r`, invariance and contraction as separate
conditions, and exactly one fixed point in the closed box as conclusion; with the block bound
`K = Z + W r` on the box, assembled from its bound `Z` of the derivative at the centre and its
bound `W` of the variation of the derivative, its contraction condition is `K η < η`. The
statement `box_fixedPoint_of_mapsTo` is wider: the derivative is needed only within the box
(there `T` is `C¹`), `K` is any bound of the blocks on the box, the invariance is any proof of
`MapsTo T (box x̄ r) (box x̄ r)`, and the index is any finite type, the empty one included. It is
narrower in two respects: the scalars are real, and the invariance read off a value bound is
proved for polynomial maps only, as sums of multilinear terms with slots
(`box_zero_of_blockPoly_remainder`), while the invariance condition `Y + Z r + ½ W r r ≤ r` of
the published theorem applies to every `C¹` map. For bilinear terms the two invariance
conditions coincide.

The contraction by a matrix is the setting of Perov's theorem, as stated in A. Gautier,
F. Tudisco, *The contractivity of cone-preserving multilinear mappings*, Nonlinearity 32 (2019),
Theorem 4.2: a self-map of a product of complete metric spaces whose vector of distances is
contracted by a nonnegative matrix of spectral radius less than `1` has exactly one fixed point.
For a nonnegative `K`, a weight `η > 0` with `K η < η` exists exactly when the spectral radius
of `K` is less than `1`.

## Spaces

The spaces `X i` are complete where the fixed point is taken; the spaces `Y i` are normed only.
-/

open Metric Set
open scoped NNReal

namespace RadiiPolynomial

variable {ι : Type*} {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)]

section Box

/-- The box of centre `xBar` and radii `r`: the product of the closed balls
`B̄(xBar i, r i)`. -/
def box (xBar : ∀ i, X i) (r : ι → ℝ) : Set (∀ i, X i) :=
  Set.univ.pi fun i => closedBall (xBar i) (r i)

theorem mem_box {xBar x : ∀ i, X i} {r : ι → ℝ} :
    x ∈ box xBar r ↔ ∀ i, ‖x i - xBar i‖ ≤ r i := by
  simp only [box, Set.mem_univ_pi, mem_closedBall, dist_eq_norm]

theorem center_mem_box {xBar : ∀ i, X i} {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) :
    xBar ∈ box xBar r :=
  mem_box.2 fun i => by simpa only [sub_self, norm_zero] using hr i

variable [∀ i, NormedSpace ℝ (X i)]

theorem convex_box (xBar : ∀ i, X i) (r : ι → ℝ) : Convex ℝ (box xBar r) :=
  convex_pi fun i _ => convex_closedBall (xBar i) (r i)

end Box

variable [∀ i, NormedSpace ℝ (X i)]
  {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)] [DecidableEq ι]

section Blocks

/-- Block `(i, j)` of a continuous linear map between products: `proj i ∘ D ∘ single j`. -/
def blk (D : (∀ i, X i) →L[ℝ] ∀ i, Y i) (i j : ι) : X j →L[ℝ] Y i :=
  (ContinuousLinearMap.proj i).comp (D.comp (ContinuousLinearMap.single ℝ X j))

/-- Component `i` of `D h` is the sum of the blocks of row `i` applied to the components
of `h`. -/
theorem apply_eq_sum_blk [Fintype ι] (D : (∀ i, X i) →L[ℝ] ∀ i, Y i) (h : ∀ i, X i) (i : ι) :
    D h i = ∑ j, blk D i j (h j) := by
  conv_lhs => rw [← ContinuousLinearMap.sum_comp_single (L := D) (v := h)]
  rw [Finset.sum_apply]
  rfl

/-- The block bound `‖(D h) i‖ ≤ ∑ j, ‖blk D i j‖ ‖h j‖`. -/
theorem norm_apply_le_sum_blk [Fintype ι] (D : (∀ i, X i) →L[ℝ] ∀ i, Y i) (h : ∀ i, X i)
    (i : ι) : ‖D h i‖ ≤ ∑ j, ‖blk D i j‖ * ‖h j‖ := by
  rw [apply_eq_sum_blk]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (blk D i j).le_opNorm (h j))

/-- **Componentwise displacement.** On a convex set `s` on which `T` has the derivative `DT z`
within `s`, with the blocks of row `i` bounded by `‖blk (DT z) i j‖ ≤ K i j`,
`‖T x i - T x' i‖ ≤ ∑ j, K i j ‖x j - x' j‖` for `x, x' ∈ s`. -/
theorem norm_sub_apply_le_sum_blk [Fintype ι] {s : Set (∀ i, X i)} {T : (∀ i, X i) → ∀ i, Y i}
    {DT : (∀ i, X i) → (∀ i, X i) →L[ℝ] ∀ i, Y i} {K : ι → ι → ℝ} {i : ι} {x x' : ∀ i, X i}
    (hs : Convex ℝ s) (hT : ∀ z ∈ s, HasFDerivWithinAt T (DT z) s z)
    (hK : ∀ z ∈ s, ∀ j, ‖blk (DT z) i j‖ ≤ K i j) (hx : x ∈ s) (hx' : x' ∈ s) :
    ‖T x i - T x' i‖ ≤ ∑ j, K i j * ‖x j - x' j‖ := by
  set g := (AffineMap.lineMap x' x : ℝ → ∀ i, X i)
  have segm : MapsTo g (Icc 0 1 : Set ℝ) s := hs.mapsTo_lineMap hx' hx
  have hD : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => T (g t) i) (DT (g t) (x - x') i) (Icc 0 1) t := fun t ht =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := Y) i).hasFDerivAt.comp_hasFDerivWithinAt _
      (hT (g t) (segm ht))).comp_hasDerivWithinAt t AffineMap.hasDerivWithinAt_lineMap segm
  have bound : ∀ t ∈ Ico (0 : ℝ) 1, ‖DT (g t) (x - x') i‖ ≤ ∑ j, K i j * ‖x j - x' j‖ :=
    fun t ht => (norm_apply_le_sum_blk _ _ _).trans (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hK _ (segm (Ico_subset_Icc_self ht)) j) (norm_nonneg _))
  simpa only [g, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' hD bound

end Blocks

section BoxTheorem

/-- **Invariance of the box.** Let `T` have the derivative `DT x` within the box at every point
of it, with `‖T xBar i - xBar i‖ ≤ y i` and `‖blk (DT x) i j‖ ≤ K i j` on the box. If
`y i + ∑ j, K i j r j ≤ r i` for every `i`, then `T` maps the box into itself. -/
theorem mapsTo_box_of_sum_le [Fintype ι] {T : (∀ i, X i) → ∀ i, X i}
    {DT : (∀ i, X i) → (∀ i, X i) →L[ℝ] ∀ i, X i} {xBar : ∀ i, X i} {r y : ι → ℝ}
    {K : ι → ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hT : ∀ x ∈ box xBar r, HasFDerivWithinAt T (DT x) (box xBar r) x)
    (hy : ∀ i, ‖T xBar i - xBar i‖ ≤ y i)
    (hK : ∀ x ∈ box xBar r, ∀ i j, ‖blk (DT x) i j‖ ≤ K i j)
    (hinv : ∀ i, y i + ∑ j, K i j * r j ≤ r i) : MapsTo T (box xBar r) (box xBar r) := by
  have hc : xBar ∈ box xBar r := center_mem_box hr
  -- `‖T x i - xBar i‖ ≤ (K r) i + y i ≤ r i`
  refine fun x hx => mem_box.2 fun i =>
    ((norm_sub_le_norm_sub_add_norm_sub _ (T xBar i) _).trans
      (add_le_add ((norm_sub_apply_le_sum_blk (convex_box xBar r) hT (fun z hz => hK z hz i) hx
        hc).trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (mem_box.1 hx j)
          ((norm_nonneg _).trans (hK xBar hc i j)))) (hy i))).trans ?_
  linarith [hinv i]

omit [DecidableEq ι] in
/-- The pairwise block estimate `‖T x i - T x' i‖ ≤ ∑ j, K i j ‖x j - x' j‖`
makes a self-map of the box contractive if `K η < η` for a positive weight `η`.
The estimate may come from derivatives or directly from differences of the step. -/
theorem box_fixedPoint_of_secants [Fintype ι] [∀ i, CompleteSpace (X i)]
    {T : (∀ i, X i) → ∀ i, X i} {xBar : ∀ i, X i} {r η : ι → ℝ}
    {K : ι → ι → ℝ} (hr : ∀ i, 0 ≤ r i) (hK0 : ∀ i j, 0 ≤ K i j)
    (hdisp : ∀ x ∈ box xBar r, ∀ x' ∈ box xBar r, ∀ i,
      ‖T x i - T x' i‖ ≤ ∑ j, K i j * ‖x j - x' j‖)
    (hmaps : MapsTo T (box xBar r) (box xBar r)) (hη : ∀ i, 0 < η i)
    (hcon : ∀ i, ∑ j, K i j * η j < η i) :
    ∃! x, x ∈ box xBar r ∧ T x = x := by
  have hc : xBar ∈ box xBar r := center_mem_box hr
  -- a contraction constant `q < 1` with `(K η) i ≤ q η i`; over an empty `ι` it is `0`
  obtain ⟨q, hq1, hq⟩ : ∃ q : ℝ≥0, q < 1 ∧ ∀ i, ∑ j, K i j * η j ≤ q * η i := by
    refine ⟨Finset.univ.sup fun i => Real.toNNReal ((∑ j, K i j * η j) / η i),
      (Finset.sup_lt_iff zero_lt_one).2 fun i _ =>
        Real.toNNReal_lt_one.2 ((div_lt_one (hη i)).2 (hcon i)), fun i => ?_⟩
    rw [← div_le_iff₀ (hη i)]
    exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2
      (Finset.le_sup (f := fun i => Real.toNNReal ((∑ j, K i j * η j) / η i))
        (Finset.mem_univ i)))
  -- weighted coordinates `u i = (η i)⁻¹ (x i - xBar i)`; the box is the closed set `s` of them
  set ψ : (∀ i, X i) → ∀ i, X i := fun u i => xBar i + η i • u i with hψ
  set φ : (∀ i, X i) → ∀ i, X i := fun x i => (η i)⁻¹ • (x i - xBar i) with hφ
  have hψφ : ∀ x, ψ (φ x) = x := fun x => funext fun i => by
    simp only [φ, ψ, smul_smul, mul_inv_cancel₀ (hη i).ne', one_smul, add_sub_cancel]
  set s : Set (∀ i, X i) := ψ ⁻¹' box xBar r with hs
  have hsc : IsComplete s := ((isClosed_set_pi fun i _ => isClosed_closedBall).preimage
    (continuous_pi fun i =>
      continuous_const.add ((continuous_apply i).const_smul (η i)))).isComplete
  have hφs : ∀ x ∈ box xBar r, φ x ∈ s := fun x hx => show ψ (φ x) ∈ _ by rwa [hψφ]
  -- the conjugate map `S = φ ∘ T ∘ ψ` of `s`
  set S : (∀ i, X i) → ∀ i, X i := fun u => φ (T (ψ u)) with hS
  have hSmaps : MapsTo S s s := fun u hu => hφs _ (hmaps hu)
  have hlip : ∀ u ∈ s, ∀ u' ∈ s, dist (S u) (S u') ≤ q * dist u u' := fun u hu u' hu' => by
    rw [dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hsum : ∑ j, K i j * ‖ψ u j - ψ u' j‖ ≤ (∑ j, K i j * η j) * ‖u - u'‖ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hK0 i j)
      simp only [ψ, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (hη j).le]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (u - u') j) (hη j).le
    have hSi : S u i - S u' i = (η i)⁻¹ • (T (ψ u) i - T (ψ u') i) := by
      simp only [S, φ, ← smul_sub, sub_sub_sub_cancel_right]
    rw [Pi.sub_apply, hSi, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hη i).le),
      inv_mul_le_iff₀ (hη i)]
    exact (hdisp _ hu _ hu' i).trans (hsum.trans
      ((mul_le_mul_of_nonneg_right (hq i) (norm_nonneg _)).trans_eq (by ring)))
  obtain ⟨u, hu, hfix, huniq⟩ :=
    exists_fixedPoint_of_mapsTo (subset_refl _) hsc ⟨φ xBar, hφs xBar hc⟩ hSmaps hlip
      (by exact_mod_cast hq1)
  refine ⟨ψ u, ⟨hu, (hψφ _).symm.trans (congrArg ψ hfix)⟩, ?_⟩
  rintro z ⟨hz, hTz⟩
  have hz' : S (φ z) = φ z := by
    change φ (T (ψ (φ z))) = φ z
    rw [hψφ, hTz]
  rw [← hψφ z, huniq _ (hφs z hz) hz']

/-- A within-derivative block bound provides the pairwise estimate for a box self-map. -/
theorem box_fixedPoint_of_mapsTo [Fintype ι] [∀ i, CompleteSpace (X i)]
    {T : (∀ i, X i) → ∀ i, X i} {DT : (∀ i, X i) → (∀ i, X i) →L[ℝ] ∀ i, X i}
    {xBar : ∀ i, X i} {r η : ι → ℝ} {K : ι → ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hT : ∀ x ∈ box xBar r, HasFDerivWithinAt T (DT x) (box xBar r) x)
    (hK : ∀ x ∈ box xBar r, ∀ i j, ‖blk (DT x) i j‖ ≤ K i j)
    (hmaps : MapsTo T (box xBar r) (box xBar r)) (hη : ∀ i, 0 < η i)
    (hcon : ∀ i, ∑ j, K i j * η j < η i) :
    ∃! x, x ∈ box xBar r ∧ T x = x :=
  box_fixedPoint_of_secants hr
    (fun i j => (norm_nonneg _).trans (hK xBar (center_mem_box hr) i j))
    (fun _ hx _ hx' i => norm_sub_apply_le_sum_blk (convex_box xBar r) hT
      (fun z hz => hK z hz i) hx hx')
    hmaps hη hcon

/-- **Box fixed-point theorem.** Let `T` have the derivative `DT x` within the box `box xBar r`
at every point of it, with `‖T xBar i - xBar i‖ ≤ y i` and `‖blk (DT x) i j‖ ≤ K i j` on the box.
If `y i + ∑ j, K i j r j ≤ r i` and `∑ j, K i j r j < r i` for every `i`, then `T` has exactly
one fixed point in the box. This is `box_fixedPoint_of_mapsTo` with the weight `η = r`. -/
theorem box_fixedPoint [Fintype ι] [∀ i, CompleteSpace (X i)] {T : (∀ i, X i) → ∀ i, X i}
    {DT : (∀ i, X i) → (∀ i, X i) →L[ℝ] ∀ i, X i} {xBar : ∀ i, X i} {r y : ι → ℝ}
    {K : ι → ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hT : ∀ x ∈ box xBar r, HasFDerivWithinAt T (DT x) (box xBar r) x)
    (hy : ∀ i, ‖T xBar i - xBar i‖ ≤ y i)
    (hK : ∀ x ∈ box xBar r, ∀ i j, ‖blk (DT x) i j‖ ≤ K i j)
    (hinv : ∀ i, y i + ∑ j, K i j * r j ≤ r i) (hcon : ∀ i, ∑ j, K i j * r j < r i) :
    ∃! x, x ∈ box xBar r ∧ T x = x :=
  box_fixedPoint_of_mapsTo hr hT hK (mapsTo_box_of_sum_le hr hT hy hK hinv)
    (fun i => (Finset.sum_nonneg fun j _ => mul_nonneg ((norm_nonneg _).trans
      (hK xBar (center_mem_box hr) i j)) (hr j)).trans_lt (hcon i)) hcon

/-- **Box zero theorem, weighted form.** Let `f` have the derivative `Df x` within the box
`box xBar r` at every point of it, let `A` be injective, `‖blk (I - A ∘ Df x) i j‖ ≤ K i j` on
the box, and let `x ↦ x - A (f x)` map the box into itself. If `∑ j, K i j η j < η i` for every
`i`, for a weight `η` with `0 < η i`, then `f` has exactly one zero in the box. -/
theorem box_zero_of_mapsTo [Fintype ι] [∀ i, CompleteSpace (X i)] {f : (∀ i, X i) → ∀ i, Y i}
    {Df : (∀ i, X i) → (∀ i, X i) →L[ℝ] ∀ i, Y i} {A : (∀ i, Y i) →L[ℝ] ∀ i, X i}
    {xBar : ∀ i, X i} {r η : ι → ℝ} {K : ι → ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hf : ∀ x ∈ box xBar r, HasFDerivWithinAt f (Df x) (box xBar r) x)
    (hA : Function.Injective A)
    (hK : ∀ x ∈ box xBar r, ∀ i j, ‖blk (I_E - A.comp (Df x)) i j‖ ≤ K i j)
    (hmaps : MapsTo (NewtonLikeMap A f) (box xBar r) (box xBar r)) (hη : ∀ i, 0 < η i)
    (hcon : ∀ i, ∑ j, K i j * η j < η i) :
    ∃! x, x ∈ box xBar r ∧ f x = 0 := by
  have hT : ∀ x ∈ box xBar r, HasFDerivWithinAt (NewtonLikeMap A f) (I_E - A.comp (Df x))
      (box xBar r) x := fun x hx =>
    (hasFDerivWithinAt_id x _).sub (A.hasFDerivAt.comp_hasFDerivWithinAt x (hf x hx))
  simpa only [fixedPoint_injective_iff_zero hA] using
    box_fixedPoint_of_mapsTo hr hT hK hmaps hη hcon

/-- **Box zero theorem.** Let `f` have the derivative `Df x` within the box `box xBar r` at every
point of it, and let `A` be injective, with `‖(A (f xBar)) i‖ ≤ y i` and
`‖blk (I - A ∘ Df x) i j‖ ≤ K i j` on the box. If `y i + ∑ j, K i j r j ≤ r i` and
`∑ j, K i j r j < r i` for every `i`, then `f` has exactly one zero in the box. -/
theorem box_zero [Fintype ι] [∀ i, CompleteSpace (X i)] {f : (∀ i, X i) → ∀ i, Y i}
    {Df : (∀ i, X i) → (∀ i, X i) →L[ℝ] ∀ i, Y i} {A : (∀ i, Y i) →L[ℝ] ∀ i, X i}
    {xBar : ∀ i, X i} {r y : ι → ℝ} {K : ι → ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hf : ∀ x ∈ box xBar r, HasFDerivWithinAt f (Df x) (box xBar r) x)
    (hA : Function.Injective A) (hy : ∀ i, ‖A (f xBar) i‖ ≤ y i)
    (hK : ∀ x ∈ box xBar r, ∀ i j, ‖blk (I_E - A.comp (Df x)) i j‖ ≤ K i j)
    (hinv : ∀ i, y i + ∑ j, K i j * r j ≤ r i) (hcon : ∀ i, ∑ j, K i j * r j < r i) :
    ∃! x, x ∈ box xBar r ∧ f x = 0 := by
  have hT : ∀ x ∈ box xBar r, HasFDerivWithinAt (NewtonLikeMap A f) (I_E - A.comp (Df x))
      (box xBar r) x := fun x hx =>
    (hasFDerivWithinAt_id x _).sub (A.hasFDerivAt.comp_hasFDerivWithinAt x (hf x hx))
  have hY : ∀ i, ‖NewtonLikeMap A f xBar i - xBar i‖ ≤ y i := fun i => by
    simpa only [NewtonLikeMap, Pi.sub_apply, sub_sub_cancel_left, norm_neg] using hy i
  simpa only [fixedPoint_injective_iff_zero hA] using box_fixedPoint hr hT hY hK hinv hcon

end BoxTheorem

/-! ## Two spaces

For normed spaces `E₁`, `E₂` in any two universes, `prodFamily E₁ E₂ : Fin 2 → Type _` is the
family `(E₁, E₂)` lifted to one universe, and `prodFamilyEquiv` identifies the product over it
with `E₁ × E₂`. Under this identification the box of radii `![r₁, r₂]` about `x̄` is
`B̄(x̄₁, r₁) × B̄(x̄₂, r₂)` (`mem_box_prodFamilyEquiv_symm_iff`), and the blocks of a continuous
linear map `D : E₁ × E₂ →L[ℝ] F₁ × F₂` have the norms of `fst ∘ D ∘ inl`, `fst ∘ D ∘ inr`,
`snd ∘ D ∘ inl` and `snd ∘ D ∘ inr` (`norm_blk_prodFamilyCLM_zero_zero` and the three others).
A box theorem on `E₁ × E₂` is the theorem over the family read through this identification.
-/

universe u₁ u₂ u₃ u₄

noncomputable section TwoSpaces

variable (E₁ : Type u₁) (E₂ : Type u₂)

/-- The two-component family `(E₁, E₂)` over `Fin 2`, lifted to the universe `max u₁ u₂`. -/
def prodFamily : Fin 2 → Type (max u₁ u₂) :=
  Fin.cons (ULift.{u₂} E₁) fun _ => ULift.{u₁} E₂

instance prodFamily.instNormedAddCommGroup [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] :
    ∀ i, NormedAddCommGroup (prodFamily E₁ E₂ i) :=
  Fin.cases (inferInstanceAs (NormedAddCommGroup (ULift E₁)))
    fun _ => inferInstanceAs (NormedAddCommGroup (ULift E₂))

instance prodFamily.instNormedSpace [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₁] [NormedSpace ℝ E₂] : ∀ i, NormedSpace ℝ (prodFamily E₁ E₂ i) :=
  Fin.cases (inferInstanceAs (NormedSpace ℝ (ULift E₁)))
    fun _ => inferInstanceAs (NormedSpace ℝ (ULift E₂))

instance prodFamily.instCompleteSpace [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    [CompleteSpace E₁] [CompleteSpace E₂] : ∀ i, CompleteSpace (prodFamily E₁ E₂ i) :=
  Fin.cases (inferInstanceAs (CompleteSpace (ULift E₁)))
    fun _ => inferInstanceAs (CompleteSpace (ULift E₂))

variable [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- The identification of the product over the family with `E₁ × E₂`. -/
def prodFamilyEquiv : (∀ i, prodFamily E₁ E₂ i) ≃L[ℝ] E₁ × E₂ :=
  (ContinuousLinearEquiv.piFinTwo ℝ (prodFamily E₁ E₂)).trans
    (ContinuousLinearEquiv.ulift.prodCongr ContinuousLinearEquiv.ulift)

variable {E₁ E₂}

@[simp] theorem prodFamilyEquiv_apply (u : ∀ i, prodFamily E₁ E₂ i) :
    prodFamilyEquiv E₁ E₂ u = ((u 0).down, (u 1).down) := rfl

@[simp] theorem prodFamilyEquiv_symm_apply_zero (x : E₁ × E₂) :
    (prodFamilyEquiv E₁ E₂).symm x 0 = ULift.up x.1 := rfl

@[simp] theorem prodFamilyEquiv_symm_apply_one (x : E₁ × E₂) :
    (prodFamilyEquiv E₁ E₂).symm x 1 = ULift.up x.2 := rfl

/-- The box of radii `![r₁, r₂]` corresponds to the product of the two closed balls. -/
theorem mem_box_prodFamilyEquiv_symm_iff {a x : E₁ × E₂} {r₁ r₂ : ℝ} :
    (prodFamilyEquiv E₁ E₂).symm x ∈ box ((prodFamilyEquiv E₁ E₂).symm a) ![r₁, r₂] ↔
      x ∈ closedBall a.1 r₁ ×ˢ closedBall a.2 r₂ := by
  rw [mem_box, Fin.forall_fin_two, mem_prod, mem_closedBall, mem_closedBall, dist_eq_norm,
    dist_eq_norm]
  rfl

variable {F₁ : Type u₃} {F₂ : Type u₄} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- A continuous linear map between the two products, as a map between the products over the
two families. -/
def prodFamilyCLM (D : E₁ × E₂ →L[ℝ] F₁ × F₂) :
    (∀ i, prodFamily E₁ E₂ i) →L[ℝ] ∀ i, prodFamily F₁ F₂ i :=
  (prodFamilyEquiv F₁ F₂).symm.toContinuousLinearMap ∘L D ∘L
    (prodFamilyEquiv E₁ E₂).toContinuousLinearMap

theorem prodFamilyCLM_apply (D : E₁ × E₂ →L[ℝ] F₁ × F₂) (u : ∀ i, prodFamily E₁ E₂ i) :
    prodFamilyCLM D u = (prodFamilyEquiv F₁ F₂).symm (D (prodFamilyEquiv E₁ E₂ u)) := rfl

/-- A map of lifted spaces acting as `g` on the lifted values has the norm of `g`. -/
private theorem norm_eq_of_apply_ulift {V : Type*} {W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ULift.{u₁} V →L[ℝ] ULift.{u₂} W}
    {g : V →L[ℝ] W} (h : ∀ v, f v = ULift.up (g v.down)) : ‖f‖ = ‖g‖ :=
  le_antisymm
    (f.opNorm_le_bound (norm_nonneg g) fun v => by rw [h, ULift.norm_up]; exact g.le_opNorm _)
    (g.opNorm_le_bound (norm_nonneg f) fun v => by
      simpa only [h, ULift.norm_up] using f.le_opNorm (ULift.up v))

theorem norm_blk_prodFamilyCLM_zero_zero (D : E₁ × E₂ →L[ℝ] F₁ × F₂) :
    ‖blk (prodFamilyCLM D) 0 0‖ =
      ‖ContinuousLinearMap.fst ℝ F₁ F₂ ∘L D ∘L ContinuousLinearMap.inl ℝ E₁ E₂‖ :=
  norm_eq_of_apply_ulift fun _ => rfl

theorem norm_blk_prodFamilyCLM_zero_one (D : E₁ × E₂ →L[ℝ] F₁ × F₂) :
    ‖blk (prodFamilyCLM D) 0 1‖ =
      ‖ContinuousLinearMap.fst ℝ F₁ F₂ ∘L D ∘L ContinuousLinearMap.inr ℝ E₁ E₂‖ :=
  norm_eq_of_apply_ulift fun _ => rfl

theorem norm_blk_prodFamilyCLM_one_zero (D : E₁ × E₂ →L[ℝ] F₁ × F₂) :
    ‖blk (prodFamilyCLM D) 1 0‖ =
      ‖ContinuousLinearMap.snd ℝ F₁ F₂ ∘L D ∘L ContinuousLinearMap.inl ℝ E₁ E₂‖ :=
  norm_eq_of_apply_ulift fun _ => rfl

theorem norm_blk_prodFamilyCLM_one_one (D : E₁ × E₂ →L[ℝ] F₁ × F₂) :
    ‖blk (prodFamilyCLM D) 1 1‖ =
      ‖ContinuousLinearMap.snd ℝ F₁ F₂ ∘L D ∘L ContinuousLinearMap.inr ℝ E₁ E₂‖ :=
  norm_eq_of_apply_ulift fun _ => rfl

end TwoSpaces

end RadiiPolynomial
