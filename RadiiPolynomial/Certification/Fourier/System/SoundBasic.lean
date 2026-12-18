import RadiiPolynomial.Certification.Fourier.System.Checks

/-!
# Soundness of the combination checks and of the head and preconditioner masses

For a record `Q : SystemFourierLeafQ L T` under `Q.Checks` (and `Q.ChunkChecks` where masses are
read), the hypotheses of `PolynomialSystem.existsUnique_rawF_jacXL` at the mixed data other than
`Z₁` and `Y₀` (those are in `SoundColumns.lean`):

* the table reads (`kerAt_tables`, `resAt₀_tables`, `resAt₁_tables`): in the band the table holds
  the exact value, off the band both sides vanish by the band checks;
* `injective_SC` from `Sinv S = 1`; `mixed_mask` from the mask condition on `c₂`;
* `tailSymbol_window`: on the modes off the head with `|n| < N₁` the checked left inverse `Dinv n`
  of the mixed symbol is the tail inverse;
* `hμ_sound` (exact inverses in the window, `SystemTransfer.isUnit_det_symbol2` beyond it) and
  `hd_sound` (finitely many window modes, the producer's uniform entry cap beyond);
* `N_sound` (the rational variation cast, `κ = 1`, unit weight), `hb_sound` (the centre band and
  `cabsU`), `AX_sound` (`PolynomialSystem.norm_AX_headMatrix_le`: head table masses, `Dinv` in
  the window, the producer's entry cap `axFarEntry` beyond), `Z₀_sound`
  (`PolynomialSystem.norm_headDefect_le` with the kernel read from the table);
* `Z₂_sound`, `r₀_pos`, `rad_sound` (casts of rational inequalities).

The helpers shared with `SoundColumns.lean` and `Certify.lean` are public here: `nodup_headList`,
`mem_offWindow`, the closed form `producerBound_eq` of the producer's price, and the casts of the
record's rational formulas to the producer's data (`pinvC_mul`, `symbol2ErrBound_eq`, `hx_cast`,
`symbol2Decay_eq`). The general facts are in their owning modules: `le_qmax` beside `qmax` in
`Checks.lean`, `FinCoeff.coeff_eq_zero_of_band` in `Algebra/Polynomial/CompPoly/Finite.lean`,
`toC_sum` and `sum_le_qsum` in `Certification/Fourier/Head.lean`, `CompPoly.normBoundK_ratCast`
and `CompPoly.lipschitzBoundK_ratCast` in `Algebra/Polynomial/CompPoly/Bounds.lean`.

Every modulus is bounded above by `cabsU` after the signed collection.
-/

open scoped ENNReal NNReal Matrix
open MvPolyBridge

namespace RadiiPolynomial.Certification.Fourier.System

noncomputable section

open RadiiPolynomial RadiiPolynomial.WeightedLp RadiiPolynomial.Fourier
open RadiiPolynomial.Fourier.IkData (headF mem_headF)

/-! ### Generic helpers -/

/-- The pair `(1, 0)` is `1`. -/
private theorem toC_one_zero : toC ((1, 0) : ℚ × ℚ) = 1 := Complex.ext (by simp) (by simp)


/-- The pair coefficient vanishes off the band of the atoms. -/
private theorem pairCoeff_eq_zero_of_band {a : FinCoeff ℤ GaussianRat} {w : ℕ}
    (ha : ∀ p ∈ a.atoms, |p.1| ≤ (w : ℤ)) {n : ℤ} (hn : (w : ℤ) < |n|) :
    pairCoeff a n = (0, 0) := by
  rw [pairCoeff, FinCoeff.coeff_eq_zero_of_band ha hn]
  rfl

/-- A fold of scaled data keeps the band of its parts. -/
private theorem band_foldr {L : ℕ} (s : Fin L → ℚ) {a : Fin L → FinCoeff ℤ GaussianRat} {w : ℕ}
    (ha : ∀ j, ∀ p ∈ (a j).atoms, |p.1| ≤ (w : ℤ)) (ls : List (Fin L)) :
    ∀ p ∈ (ls.foldr (fun j acc => algebraMap ℚ GaussianRat (s j) • a j + acc) 0).atoms,
      |p.1| ≤ (w : ℤ) := by
  induction ls with
  | nil => exact fun p hp => absurd hp List.not_mem_nil
  | cons j l ih =>
    intro p hp
    rcases List.mem_append.1 hp with h | h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
      exact ha j q hq
    · exact ih p h

/-- The combination `mixFin` keeps the band of its parts. -/
private theorem band_mixFin {L : ℕ} (s : Fin L → ℚ) {a : Fin L → FinCoeff ℤ GaussianRat}
    {w : ℕ} (ha : ∀ j, ∀ p ∈ (a j).atoms, |p.1| ≤ (w : ℤ)) :
    ∀ p ∈ (mixFin s a).atoms, |p.1| ≤ (w : ℤ) :=
  band_foldr s ha _

/-- The entry of index `δ + w` of a list over `idx w` is the value at `δ`, for `|δ| ≤ w`. -/
private theorem getD_map_idx (w : ℕ) (g : ℤ → ℚ × ℚ) {δ : ℤ} (hδ : |δ| ≤ (w : ℤ)) :
    ((idx w).map g).getD (δ + w).toNat (0, 0) = g δ := by
  obtain ⟨h1, h2⟩ := abs_le.1 hδ
  have hk : (δ + w).toNat < ((idx w).map g).length := by
    simp only [idx, List.length_map, List.length_range]
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  simp only [idx, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply]
  congr 1
  omega

/-- The entry `l` of a list over `finRange L` is the value at `l`. -/
private theorem getD_map_finRange {α : Type*} {L : ℕ} (f : Fin L → α) (d : α) (l : Fin L) :
    ((List.finRange L).map f).getD l.val d = f l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some]
  simp

/-- A read of an array made from a list is the read of the list. -/
private theorem toArray_getD {α : Type*} (l : List α) (i : ℕ) (d : α) :
    l.toArray.getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD]

namespace SystemFourierLeafQ

variable {L T : ℕ} (Q : SystemFourierLeafQ L T)

/-! ### The table reads -/

/-- The kernel table reads the exact finite evaluation of the kernel. -/
theorem kerAt_tables (hL : Q.Checks) (l j : Fin L) (δ : ℤ) :
    Q.kerAt Q.tables l j δ = pairCoeff (Q.kernelFin l j) δ := by
  unfold kerAt
  split_ifs with hδ
  · simp only [tables, coeffRow, toArray_getD, getD_map_finRange]
    exact getD_map_idx Q.w _ hδ
  · exact (pairCoeff_eq_zero_of_band (hL.band_kernel l j) (not_le.1 hδ)).symm

/-- The constant residual table reads `resQ₀`. -/
theorem resAt₀_tables (hL : Q.Checks) (i : Fin L) (n : ℤ) :
    Q.resAt₀ Q.tables i n = Q.resQ₀ i n := by
  unfold resAt₀
  split_ifs with hn
  · simp only [tables, resRow₀, toArray_getD, getD_map_finRange]
    exact getD_map_idx Q.wRes _ hn
  · have hn' := not_le.1 hn
    simp only [resQ₀, gMix₀, pairCoeff_eq_zero_of_band (hL.band_centre _) hn',
      pairCoeff_eq_zero_of_band (hL.band_fmixEval i) hn',
      pairCoeff_eq_zero_of_band (band_mixFin (Q.S i) hL.band_g₀) hn']
    simp [csub, cmul]

/-- The residual slope table reads `resQ₁`. -/
theorem resAt₁_tables (hL : Q.Checks) (i : Fin L) (n : ℤ) :
    Q.resAt₁ Q.tables i n = Q.resQ₁ i n := by
  unfold resAt₁
  split_ifs with hn
  · simp only [tables, resRow₁, toArray_getD, getD_map_finRange]
    exact getD_map_idx Q.wRes _ hn
  · simp only [resQ₁, gMix₁,
      pairCoeff_eq_zero_of_band (band_mixFin (Q.S i) hL.band_g₁) (not_le.1 hn)]
    simp [csub]

/-! ### The row mix and the mixed symbol -/

/-- The row mix is injective (from `Sinv S = 1`). -/
theorem injective_SC (hL : Q.Checks) : Function.Injective Q.SC.mulVec := by
  have h1 : matC Q.Sinv * Q.SC = 1 := by
    have h := congrArg (Rat.castHom ℂ).mapMatrix hL.sinv
    rwa [map_mul, map_one] at h
  intro v w h
  rw [← Matrix.one_mulVec v, ← Matrix.one_mulVec w, ← h1, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, h]

/-- The mask condition of the mixed second-order matrix (from the one on `c₂`). -/
theorem mixed_mask (hL : Q.Checks) :
    ∀ i j, Q.second j = false → matC Q.c₂m i j = 0 := by
  intro i j hj
  rw [matC, Matrix.map_apply, c₂m, Matrix.mul_apply,
    Finset.sum_eq_zero fun l _ => by rw [hL.mask l j hj, mul_zero], Rat.cast_zero]

/-- The head list has no duplicates. -/
theorem nodup_headList : Q.headList.Nodup := by
  unfold headList
  cases Q.head with
  | none => exact List.nodup_nil
  | some N => exact nodup_idx N

/-- A mode of `offWindow` lies off the head. -/
private theorem notMem_F_of_offWindow {n : ℤ} (hn : n ∈ Q.offWindow) : n ∉ Q.F := by
  rw [mem_F_iff_inHead]
  simpa using (List.mem_filter.1 hn).2

/-- A mode off the head with `|n| < N₁` lies in `offWindow`. -/
theorem mem_offWindow {n : ℤ} (hn : |n| < (Q.N₁ : ℤ)) (hF : n ∉ Q.F) : n ∈ Q.offWindow := by
  refine List.mem_filter.2 ⟨mem_idx.2 ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := abs_lt.1 hn
    omega
  · rw [mem_F_iff_inHead] at hF
    simpa using hF

/-- A mode `|n| ≥ N₁` lies off the head (the head fits inside the window). -/
private theorem notMem_F_of_le (hL : Q.Checks) {n : ℤ} (hn : (Q.N₁ : ℤ) ≤ |n|) : n ∉ Q.F := by
  have hfit := hL.headFits
  rcases h : Q.head with _ | N <;> simp only [F, headFits, h] at hfit ⊢
  · exact Finset.notMem_empty n
  · rw [mem_headF]
    exact not_le.2 (lt_of_lt_of_le (by exact_mod_cast hfit) hn)

/-- The checked window inverse is a left inverse of the mixed symbol. -/
private theorem Dinv_mul (hL : Q.Checks) {n : ℤ} (hn : n ∈ Q.offWindow) :
    (Matrix.of fun i j => toC (Q.Dinv n i j)) * Q.μmix n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply, μmix_apply, ← toC_cmul]
  rw [← toC_sum, hL.dinv n hn i j]
  split_ifs
  · exact toC_one_zero
  · exact toC_zero

/-- The exact window inverses are the tail inverse: for `n` in `offWindow`,
`tailSymbol F μmix n = toC ∘ Dinv n`. -/
theorem tailSymbol_window (hL : Q.Checks) {n : ℤ} (hn : n ∈ Q.offWindow) (i j : Fin L) :
    Pi.tailSymbol (Q.F : Set ℤ) Q.μmix n i j = toC (Q.Dinv n i j) := by
  rw [Pi.tailSymbol_of_notMem (fun h => Q.notMem_F_of_offWindow hn (Finset.mem_coe.1 h)),
    Matrix.inv_eq_left_inv (Q.Dinv_mul hL hn)]
  rfl

/-! ### The producer at the mixed data -/

/-- The mixed principal matrix commutes with the cast to `ℂ`. -/
private theorem principal_matC :
    SystemTransfer.principal Q.second (matC Q.c₁m) (matC Q.c₂m) = matC Q.principalMix := by
  ext i j
  simp only [SystemTransfer.principal, matC, Matrix.map_apply, principalMix]
  split_ifs <;> rfl

/-- The cast of `Pinv · principal(S c₁, S c₂) = 1`: the cast of `Pinv` is a left inverse of the
complex mixed principal matrix. -/
theorem pinvC_mul (hP : Q.Pinv * Q.principalMix = 1) :
    matC Q.Pinv * SystemTransfer.principal Q.second (matC Q.c₁m) (matC Q.c₂m) = 1 := by
  rw [principal_matC]
  have h := congrArg (Rat.castHom ℂ).mapMatrix hP
  rwa [map_mul, map_one] at h

/-- The error envelope of the complex mixed symbol is the cast of `errQ`. -/
theorem symbol2ErrBound_eq (m l : Fin L) :
    SystemTransfer.symbol2ErrBound Q.second (matC Q.c₀m) (matC Q.c₁m) Q.N₁ m l =
      ((Q.errQ m l : ℚ) : ℝ) := by
  simp only [SystemTransfer.symbol2ErrBound, errQ, matC, Matrix.map_apply,
    Complex.norm_ratCast]
  split_ifs <;> push_cast <;> rfl

/-- The cast of the absorption check: the absorption hypothesis of the producer at the complex
mixed data. -/
theorem hx_cast (hx : ∀ i, ∑ l, ∑ m, |Q.Pinv i m| * Q.errQ m l ≤ Q.x i) (i : Fin L) :
    ∑ l, ∑ m, ‖matC Q.Pinv i m‖ *
        SystemTransfer.symbol2ErrBound Q.second (matC Q.c₀m) (matC Q.c₁m) Q.N₁ m l ≤
      (Q.x i : ℝ) := by
  simp only [symbol2ErrBound_eq]
  simp only [matC, Matrix.map_apply, Complex.norm_ratCast]
  exact_mod_cast hx i

/-- The decay of the producer at an integer mode is the cast of `decayQ`. -/
theorem symbol2Decay_eq (i : Fin L) (n : ℤ) :
    SystemTransfer.symbol2Decay Q.second i n = ((Q.decayQ i n : ℚ) : ℝ) := by
  simp only [SystemTransfer.symbol2Decay, decayQ]
  split_ifs <;> push_cast <;> rfl

/-- The producer's price in closed form: `ρ (U((Pinv v)_i) + x_i/(1 − θ) · max_l U((Pinv v)_l))`. -/
theorem producerBound_eq (ρ : ℚ) (v : Fin L → ℚ × ℚ) (i : Fin L) :
    Q.producerBound ρ v i = ρ * (cabsU (Q.pinvApply v i) +
      Q.absorb i * qmax ((List.finRange L).map fun l => cabsU (Q.pinvApply v l))) := by
  rw [producerBound, producerOf, pinvU, getD_map_finRange]

/-- **The producer's entry cap**: for `|n| ≥ N₁` the tail inverse entry is at most
`axFarEntry i j`. -/
private theorem norm_tail_far (hL : Q.Checks) {n : ℤ} (hn : (Q.N₁ : ℤ) ≤ |n|) (i j : Fin L) :
    ‖Pi.tailSymbol (Q.F : Set ℤ) Q.μmix n i j‖ ≤ Q.axFarEntry i j := by
  rw [Pi.tailSymbol_of_notMem (fun h => Q.notMem_F_of_le hL hn (Finset.mem_coe.1 h))]
  refine (SystemTransfer.norm_symbol2_inv_apply_le_uniform Q.second _ _ _ _ (Q.mixed_mask hL)
    (Q.pinvC_mul hL.pinv) hL.one_le_N₁ (Q.hx_cast hL.absorption) (θ := Q.θ)
    (fun i => by exact_mod_cast hL.x_le_θ i) (by exact_mod_cast hL.θ_lt_one) hn i j
    fun l => (Complex.norm_ratCast _).trans_le ((Rat.cast_abs _).symm.trans_le
      (Rat.cast_le.2 (le_qmax (List.mem_map.2 ⟨l, List.mem_finRange l, rfl⟩))))).trans_eq ?_
  show _ * (‖((Q.Pinv i j : ℚ) : ℂ)‖ + _) = _
  rw [Complex.norm_ratCast, Q.symbol2Decay_eq, axFarEntry, absorb]
  push_cast
  ring

/-- **`hμ`**: the mixed symbol is invertible off the head (exact inverses in the window, the
producer `isUnit_det_symbol2` beyond it). -/
theorem hμ_sound (hL : Q.Checks) : ∀ k ∉ Q.F, IsUnit (Q.μmix k).det := by
  intro k hk
  by_cases hkN : |k| < (Q.N₁ : ℤ)
  · exact Matrix.isUnit_det_of_left_inverse
      (Q.Dinv_mul hL (Q.mem_offWindow hkN hk))
  · exact SystemTransfer.isUnit_det_symbol2 Q.second _ _ _ _ (Q.mixed_mask hL)
      (Q.pinvC_mul hL.pinv) hL.one_le_N₁ (Q.hx_cast hL.absorption) (θ := Q.θ)
      (fun i => by exact_mod_cast hL.x_le_θ i) (by exact_mod_cast hL.θ_lt_one) (not_lt.1 hkN)

/-- **`hd`**: the entries of the tail inverse of the mixed symbol are bounded (finitely many
window modes, the producer's uniform entry caps beyond). -/
theorem hd_sound (hL : Q.Checks) :
    ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (Q.F : Set ℤ) Q.μmix n i j‖) := by
  intro i j
  refine ⟨max (∑ n ∈ headF Q.N₁, ‖Pi.tailSymbol (Q.F : Set ℤ) Q.μmix n i j‖)
    (Q.axFarEntry i j : ℝ), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : |n| ≤ (Q.N₁ : ℤ)
  · exact le_max_of_le_left (Finset.single_le_sum
      (f := fun n => ‖Pi.tailSymbol (Q.F : Set ℤ) Q.μmix n i j‖) (fun _ _ => norm_nonneg _)
      (mem_headF.2 hn))
  · exact le_max_of_le_right (Q.norm_tail_far hL (not_le.1 hn).le i j)

/-! ### The bounds -/

/-- **`hN`**: the variation of every mixed collected row, at `K = 1` and the unit weight. -/
theorem N_sound (hL : Q.Checks) (l : Fin L) :
    (Q.fmix l).lipschitzBoundK (1 : ℝ) (FiberTrivialization.weight (E := E) 0)
        ((fun i => (Q.β i : ℝ)) + fun _ => (Q.r₀ : ℝ)) -
      (Q.fmix l).lipschitzBoundK (1 : ℝ) (FiberTrivialization.weight (E := E) 0)
        (fun i => (Q.β i : ℝ)) ≤ Q.Nvar := by
  have h : ((Q.variation l : ℚ) : ℝ) ≤ Q.Nvar := Rat.cast_le.2 (hL.variation_le l)
  rw [variation, Rat.cast_sub, CompPoly.lipschitzBoundK_ratCast,
    CompPoly.lipschitzBoundK_ratCast] at h
  rw [weight_eq_one]
  convert h using 3 <;> first | (funext x; simp) | simp

/-- **`hb`**: the components of the centre are bounded by `β`. -/
theorem hb_sound (hL : Q.Checks) (hC : Q.ChunkChecks) (i : Fin L) : ‖Q.xBar i‖ ≤ Q.β i := by
  refine (norm_eq_sum_of_coeff_eq (Q.xBar i) (headF Q.wRes) _ (Q.coeff_xBar i)
    fun n hn => ?_).trans_le ?_
  · rw [pairCoeff_eq_zero_of_band (hL.band_centre i) (not_le.1 fun h => hn (mem_headF.2 h)),
      toC_zero]
  · simp only [weight_eq_one, mul_one]
    exact (sum_le_qsum (nodup_idx Q.wRes) (fun _ => by rw [Finset.mem_Icc, mem_idx])
      fun n _ => norm_le_cabsU (pairCoeff (Q.centre i) n)).trans
        (Rat.cast_le.2 (hC.centreNorm i))

/-- **`hAX`**: the preconditioner `A_X = M_h P_F + T_F` is bounded by `Λ`. -/
theorem AX_sound (hL : Q.Checks) (hC : Q.ChunkChecks) :
    ‖PolynomialSystem.AX Q.F Q.μmix (Q.hd_sound hL) Q.MhOp‖ ≤ Q.Λ := by
  refine PolynomialSystem.norm_AX_headMatrix_le Q.F Q.μmix (Q.hd_sound hL)
    (fun i n j k => toC (Q.Mh i n j k)) (b := fun i j => (Q.bΛ i j : ℝ))
    (fun i j k hk => ?_) (fun i j k hk => ?_) (fun i => by exact_mod_cast hL.rowSum_bΛ i)
    (by exact_mod_cast hL.Λ_nonneg)
  · simp only [weight_eq_one, mul_one]
    exact (sum_le_qsum Q.nodup_headList Q.mem_F fun n _ => norm_le_cabsU (Q.Mh i n j k)).trans
      (Rat.cast_le.2 (hC.axHead k ((Q.mem_F k).1 hk) i j))
  · by_cases hkN : |k| < (Q.N₁ : ℤ)
    · have hw := Q.mem_offWindow hkN hk
      rw [Q.tailSymbol_window hL hw]
      exact (norm_le_cabsU _).trans (Rat.cast_le.2 (hC.axWindow k hw i j))
    · exact (Q.norm_tail_far hL (not_lt.1 hkN) i j).trans (Rat.cast_le.2 (hC.axFar i j))

/-- The entry `z0Entry` at the record's tables is the column rule of the head defect. -/
private theorem toC_z0Entry (hL : Q.Checks) (i j : Fin L) (k n : ℤ) :
    toC (Q.z0Entry Q.tables i j k n) = (if n = k ∧ i = j then 1 else 0) -
      ∑ l, (toC (Q.Mh i n l k) * Q.μmix k l j -
        ∑ k' ∈ Q.F, toC (Q.Mh i n l k') * toC (pairCoeff (Q.kernelFin l j) (k' - k))) := by
  rw [z0Entry, headLeak, toC_cadd, toC_csub, toC_sum, toC_sum, Finset.sum_sub_distrib,
    sub_sub_eq_add_sub, add_sub_right_comm]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) (Finset.sum_congr rfl fun l _ => ?_)
  · split_ifs
    · exact toC_one_zero
    · exact toC_zero
  · exact Finset.sum_congr rfl fun l _ => by rw [toC_cmul, ← μmix_apply]
  · rw [toC_csum, ← sum_eq_list Q.nodup_headList Q.mem_F]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [toC_cmul, kerAt_tables _ hL]

/-- **`hZ₀`**: the head defect `P_F − M_h K_F(J)` at the exact Jacobian. -/
theorem Z₀_sound (hL : Q.Checks) (hC : Q.ChunkChecks) :
    ‖Pi.headProj Q.F - Q.MhOp ∘L Pi.headBlock Q.F Q.μmix Q.J‖ ≤ Q.Z₀ := by
  refine PolynomialSystem.norm_headDefect_le Q.F Q.μmix (fun i n j k => toC (Q.Mh i n j k)) Q.J
    (fun l j δ => toC (pairCoeff (Q.kernelFin l j) δ)) (fun j k l n => Q.coeff_J_single j l k n)
    (b := fun i j => (Q.bZ₀ i j : ℝ)) (fun i j k hk => ?_)
    (fun i => by exact_mod_cast hL.rowSum_bZ₀ i) (by exact_mod_cast hL.Z₀_nonneg)
  simp only [weight_eq_one, mul_one]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ =>
    congrArg norm (Q.toC_z0Entry hL i j k n).symm)) ?_
  exact (sum_le_qsum Q.nodup_headList Q.mem_F
    fun n _ => norm_le_cabsU (Q.z0Entry Q.tables i j k n)).trans
    (Rat.cast_le.2 (hC.z0 k ((Q.mem_F k).1 hk) i j))

/-- **`hZ₂`**: `Λ Nvar ≤ Z₂ r₀`. -/
theorem Z₂_sound (hL : Q.Checks) : (Q.Λ : ℝ) * Q.Nvar ≤ Q.Z₂ * Q.r₀ := by
  exact_mod_cast hL.Λ_mul_Nvar_le

/-- **`hr₀`**: the radius is positive. -/
theorem r₀_pos (hL : Q.Checks) : (0 : ℝ) < Q.r₀ := by
  exact_mod_cast hL.radius_pos

/-- **`hrad`**: the radii polynomial is negative at `r₀`
(`generalRadiiPolynomial_neg_of_Q_const`). -/
theorem rad_sound (hL : Q.Checks) :
    generalRadiiPolynomial (Q.Y₀ : ℝ) (Q.Z₀ : ℝ) (Q.Z₁ : ℝ) (fun _ => (Q.Z₂ : ℝ)) (Q.r₀ : ℝ) <
      0 :=
  generalRadiiPolynomial_neg_of_Q_const _ _ _ _ _ hL.radii_neg

end SystemFourierLeafQ

end

end RadiiPolynomial.Certification.Fourier.System
