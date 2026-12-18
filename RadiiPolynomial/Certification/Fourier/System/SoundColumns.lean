import RadiiPolynomial.Certification.Fourier.System.SoundBasic

/-!
# Soundness of the column checks: `Z₁` and `Y₀`

For a record `Q : SystemFourierLeafQ L T` under `Q.Checks` and `Q.ChunkChecks`:

* `Z₁_sound`: `‖T_F J + M_h P_F J Q_F‖ ≤ Z₁` through
  `PolynomialSystem.norm_tailDiag_comp_add_headLeakage_le` with the kernel read from the table,
  the kernel band `D = [−w, w]` and the window `W = [−(N₁ − 1), N₁ − 1] ⊇ F` (`headFits`). A near
  column `|k| < N₁ + w` sums its outputs `F ∪ (k + D)` once, as the list `nearOutputs k`: a head
  output carries the leakage (only for `k` off the head), an output off the head the tail inverse
  on the signed kernel vector, exact in the window (`tailSymbol_window`) and priced by the
  producer of module D at the decay of the output beyond it. A far column has every output beyond
  the window and off the head, priced by the producer at the decay of `N₁`.
* `Y₀_sound`: `‖G x̄‖ ≤ Y₀` for every `|ε| ≤ epsBar` through
  `PolynomialSystem.norm_G_headMatrix_le` with `S = [−wRes, wRes]`. The residual at the centre is
  the constant table plus `ε` times the slope table; the triangle inequality and `|ε| ≤ epsBar`
  give the constant part plus `epsBar` times the slope, each split into the head (through `Mh`)
  and the tail (as for `Z₁`).

Every modulus is bounded by `cabsU` after the signed collection.
-/

open scoped ENNReal NNReal Matrix
open MvPolyBridge

namespace RadiiPolynomial.Certification.Fourier.System

noncomputable section

open RadiiPolynomial RadiiPolynomial.WeightedLp RadiiPolynomial.Fourier
open RadiiPolynomial.Fourier.IkData (headF)

/-! ### Generic helpers -/

/-- The parameter bound `‖a + ε b‖ ≤ ‖a‖ + e ‖b‖` for `|ε| ≤ e`. -/
private theorem norm_add_real_mul_le {a b : ℂ} {ε e : ℝ} (hε : |ε| ≤ e) :
    ‖a + (ε : ℂ) * b‖ ≤ ‖a‖ + e * ‖b‖ := by
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hε (norm_nonneg _)

namespace SystemFourierLeafQ

variable {L T : ℕ} (Q : SystemFourierLeafQ L T)

/-! ### The head as a Boolean -/

/-- Off the head, `inHead` is false. -/
private theorem inHead_eq_false {n : ℤ} (hn : n ∉ Q.F) : Q.inHead n = false := by
  rw [← Bool.not_eq_true, ← Q.mem_F_iff_inHead]
  exact hn

/-! ### The producer on rational vectors -/

/-- `decayQ` is nonnegative. -/
private theorem decayQ_nonneg (i : Fin L) (n : ℤ) : 0 ≤ Q.decayQ i n := by
  unfold decayQ
  split_ifs <;> positivity

/-- `Pinv` applied to a cast rational vector is the cast of `pinvApply`. -/
private theorem pinvC_mulVec (v : Fin L → ℚ × ℚ) (l : Fin L) :
    (matC Q.Pinv *ᵥ fun m => toC (v m)) l = toC (Q.pinvApply v l) := by
  simp only [Matrix.mulVec, dotProduct, pinvApply, toC_sum, toC_cscale, matC, Matrix.map_apply]

/-- The bound `V ≥ max_l ‖(Pinv v)_l‖` of the producer. -/
private theorem norm_pinvC_mulVec_le (v : Fin L → ℚ × ℚ) (l : Fin L) :
    ‖(matC Q.Pinv *ᵥ fun m => toC (v m)) l‖ ≤
      (qmax ((List.finRange L).map fun l => cabsU (Q.pinvApply v l)) : ℝ) := by
  rw [Q.pinvC_mulVec]
  exact (norm_le_cabsU _).trans
    (Rat.cast_le.2 (le_qmax (List.mem_map.2 ⟨l, List.mem_finRange l, rfl⟩)))

/-- The module-D bound at the decay `ρ_i(m)` prices to `producerBound (decayQ i m)`. -/
private theorem producer_step {n m : ℤ} (v : Fin L → ℚ × ℚ) (i : Fin L)
    (h : ‖((Q.μmix n)⁻¹ *ᵥ fun l => toC (v l)) i‖ ≤
      SystemTransfer.symbol2Decay Q.second i m *
        (‖(matC Q.Pinv *ᵥ fun l => toC (v l)) i‖ + (Q.x i : ℝ) / (1 - Q.θ) *
          (qmax ((List.finRange L).map fun l => cabsU (Q.pinvApply v l)) : ℝ))) :
    ‖∑ l, (Q.μmix n)⁻¹ i l * toC (v l)‖ ≤ Q.producerBound (Q.decayQ i m) v i := by
  refine h.trans ?_
  rw [Q.pinvC_mulVec, Q.symbol2Decay_eq, producerBound_eq]
  unfold absorb
  push_cast
  exact mul_le_mul_of_nonneg_left (add_le_add (norm_le_cabsU _) le_rfl)
    (Rat.cast_nonneg.2 (Q.decayQ_nonneg i m))

/-- **The producer beyond the window**: for `|n| ≥ N₁`, the component `i` of `μmix(n)⁻¹ v` is
priced by `producerBound` at the decay of `n`. -/
private theorem norm_inv_mulVec_le (hL : Q.Checks) {n : ℤ} (hn : (Q.N₁ : ℤ) ≤ |n|)
    (v : Fin L → ℚ × ℚ) (i : Fin L) :
    ‖∑ l, (Q.μmix n)⁻¹ i l * toC (v l)‖ ≤ Q.producerBound (Q.decayQ i n) v i := by
  exact Q.producer_step v i (SystemTransfer.norm_symbol2_inv_mulVec_le Q.second (matC Q.c₀m)
    (matC Q.c₁m) (matC Q.c₂m) (matC Q.Pinv) (Q.mixed_mask hL) (Q.pinvC_mul hL.pinv)
    hL.one_le_N₁ (Q.hx_cast hL.absorption) (fun i => Rat.cast_le.2 (hL.x_le_θ i))
    (by exact_mod_cast hL.θ_lt_one) hn _ (Q.norm_pinvC_mulVec_le v) i)

/-- **The producer, uniformly beyond the window**: for `|n| ≥ N₁`, the component `i` of
`μmix(n)⁻¹ v` is priced by `producerBound` at the decay of `N₁`. -/
private theorem norm_inv_mulVec_le_uniform (hL : Q.Checks) {n : ℤ} (hn : (Q.N₁ : ℤ) ≤ |n|)
    (v : Fin L → ℚ × ℚ) (i : Fin L) :
    ‖∑ l, (Q.μmix n)⁻¹ i l * toC (v l)‖ ≤ Q.producerBound (Q.decayQ i Q.N₁) v i := by
  exact Q.producer_step v i (SystemTransfer.norm_symbol2_inv_mulVec_le_uniform Q.second
    (matC Q.c₀m) (matC Q.c₁m) (matC Q.c₂m) (matC Q.Pinv) (Q.mixed_mask hL)
    (Q.pinvC_mul hL.pinv) hL.one_le_N₁ (Q.hx_cast hL.absorption)
    (fun i => Rat.cast_le.2 (hL.x_le_θ i)) (by exact_mod_cast hL.θ_lt_one) hn _
    (Q.norm_pinvC_mulVec_le v) i)

/-- **The price of a tail output**: for `n` off the head, the component `i` of
`tailSymbol F μmix n · v` is at most `invBound n v i` (exact in the window, the producer
beyond it). -/
private theorem norm_tail_le (hL : Q.Checks) {n : ℤ} (hn : n ∉ Q.F) (v : Fin L → ℚ × ℚ)
    (i : Fin L) :
    ‖∑ l, Pi.tailSymbol (Q.F : Set ℤ) Q.μmix n i l * toC (v l)‖ ≤ Q.invBound n v i := by
  unfold invBound
  split_ifs with hw
  · have hw' : |n| < (Q.N₁ : ℤ) := of_decide_eq_true hw
    have hoff := Q.mem_offWindow hw' hn
    refine le_of_eq_of_le (congrArg norm ?_) (norm_le_cabsU _)
    rw [toC_sum]
    simp only [toC_cmul, Q.tailSymbol_window hL hoff]
  · have hw' : (Q.N₁ : ℤ) ≤ |n| := not_lt.1 fun h => hw (decide_eq_true h)
    rw [Pi.tailSymbol_of_notMem fun h => hn (Finset.mem_coe.1 h)]
    exact Q.norm_inv_mulVec_le hL hw' v i

/-! ### `Z₁` -/

/-- The outputs of a near column, as a `Finset` and as the list `nearOutputs`. -/
private theorem mem_nearOutputs (k n : ℤ) :
    n ∈ Q.F ∪ (headF Q.w).image (fun δ => k + δ) ↔ n ∈ Q.nearOutputs k := by
  rw [nearOutputs, kerList, List.mem_append, List.mem_filter, List.mem_map, Finset.mem_union,
    Finset.mem_image, Q.mem_F]
  constructor
  · rintro (h | ⟨δ, hδ, rfl⟩)
    · exact Or.inl h
    · by_cases hh : k + δ ∈ Q.headList
      · exact Or.inl hh
      · refine Or.inr ⟨⟨δ, mem_idx.2 (Finset.mem_Icc.1 hδ), rfl⟩, ?_⟩
        rw [← Q.mem_F] at hh
        rw [Q.inHead_eq_false hh]
        rfl
  · rintro (h | ⟨⟨δ, hδ, rfl⟩, -⟩)
    · exact Or.inl h
    · exact Or.inr ⟨δ, Finset.mem_Icc.2 (mem_idx.1 hδ), rfl⟩

/-- The outputs of a near column are listed once. -/
private theorem nodup_nearOutputs (k : ℤ) : (Q.nearOutputs k).Nodup := by
  rw [nearOutputs]
  refine List.nodup_append.2 ⟨Q.nodup_headList,
    ((nodup_idx Q.w).map fun a b h => add_left_cancel h).filter _, ?_⟩
  intro a ha b hb hab
  subst hab
  have h2 := (List.mem_filter.1 hb).2
  rw [(Q.mem_F_iff_inHead a).1 ((Q.mem_F a).2 ha)] at h2
  exact absurd h2 (by decide)

/-- **The price of one output of a near column** of `T_F J + M_h P_F J Q_F`. -/
private theorem norm_nearRule_le (hL : Q.Checks) (i j : Fin L) (k n : ℤ) :
    ‖∑ l, Pi.tailSymbol (Q.F : Set ℤ) Q.μmix n i l * toC (Q.kerAt Q.tables l j (n - k)) +
        if k ∉ Q.F ∧ n ∈ Q.F then
          ∑ l, ∑ k' ∈ Q.F, toC (Q.Mh i n l k') * toC (Q.kerAt Q.tables l j (k' - k))
        else 0‖ ≤
      Q.nearEntryBound Q.tables i j k n := by
  unfold nearEntryBound
  by_cases hn : n ∈ Q.F
  · rw [ite_eq_left ((Q.mem_F_iff_inHead n).1 hn), Finset.sum_eq_zero fun l _ => by
      rw [Pi.tailSymbol_of_mem (Finset.mem_coe.2 hn), Matrix.zero_apply, zero_mul], zero_add]
    by_cases hk : k ∈ Q.F
    · rw [ite_eq_right fun h => h.1 hk, ite_eq_left ((Q.mem_F_iff_inHead k).1 hk), norm_zero,
        Rat.cast_zero]
    · rw [ite_eq_left ⟨hk, hn⟩, ite_eq_right (Bool.eq_false_iff.1 (Q.inHead_eq_false hk))]
      refine le_of_eq_of_le (congrArg norm ?_) (norm_le_cabsU _)
      rw [headLeak, toC_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [toC_csum, ← sum_eq_list Q.nodup_headList Q.mem_F]
      simp only [toC_cmul]
  · rw [ite_eq_right (Bool.eq_false_iff.1 (Q.inHead_eq_false hn)), ite_eq_right fun h => hn h.2,
      add_zero]
    exact Q.norm_tail_le hL hn _ i

/-- **`hZ₁`**: the tail part `T_F J + M_h P_F J Q_F` of the derivative defect. -/
theorem Z₁_sound (hL : Q.Checks) (hC : Q.ChunkChecks) :
    ‖Pi.tailDiag (Q.F : Set ℤ) Q.μmix (Q.hd_sound hL) ∘L Q.J +
      Q.MhOp ∘L Pi.headProj Q.F ∘L Q.J ∘L Pi.tailProj Q.F‖ ≤ Q.Z₁ := by
  have hN₁ := hL.one_le_N₁
  have hfit := hL.headFits
  have hFW : Q.F ⊆ headF (Q.N₁ - 1) := by
    rcases hN : Q.head with _ | N <;> simp only [F, headFits, hN] at hfit ⊢
    · exact Finset.empty_subset _
    · exact Finset.Icc_subset_Icc (by omega) (by omega)
  refine PolynomialSystem.norm_tailDiag_comp_add_headLeakage_le Q.F Q.μmix (Q.hd_sound hL)
    (fun i n j k => toC (Q.Mh i n j k)) Q.J (fun l j δ => toC (Q.kerAt Q.tables l j δ))
    (headF Q.w) (fun j k l n => ?_) (fun l j δ hδ => ?_) (headF (Q.N₁ - 1)) hFW
    (b := fun i j => (Q.bZ₁ i j : ℝ)) (fun i j k hk => ?_) (fun i j k hk => ?_)
    (fun i => by exact_mod_cast hL.rowSum_bZ₁ i) (by exact_mod_cast hL.Z₁_nonneg)
  · rw [Q.coeff_J_single, Q.kerAt_tables hL]
  · rw [kerAt, ite_eq_right fun h => hδ (Finset.mem_Icc.2 (abs_le.1 h)), toC_zero]
  · -- A near column: its outputs are `nearOutputs k`.
    obtain ⟨δ, hδ, hkδ⟩ := hk
    rw [Finset.mem_Icc] at hδ hkδ
    have hkN : k ∈ Q.nearCols := mem_idx.2 ⟨by omega, by omega⟩
    simp only [weight_eq_one, mul_one]
    exact (sum_le_qsum (Q.nodup_nearOutputs k) (Q.mem_nearOutputs k)
      (g := Q.nearEntryBound Q.tables i j k) fun n _ => Q.norm_nearRule_le hL i j k n).trans
      (Rat.cast_le.2 (hC.near k hkN i j))
  · -- A far column: every output lies beyond the window and off the head.
    simp only [weight_eq_one, mul_one]
    refine (sum_le_qsum (nodup_idx Q.w) (fun n => by rw [Finset.mem_Icc, mem_idx])
      (g := fun δ => Q.producerBound (Q.decayQ i Q.N₁) (fun l => Q.kerAt Q.tables l j δ) i)
      fun δ hδ => ?_).trans (Rat.cast_le.2 (hC.far i j))
    have hout := hk δ hδ
    have hnF : k + δ ∉ Q.F := fun h => hout (hFW h)
    rw [Finset.mem_Icc] at hout
    have hbig : (Q.N₁ : ℤ) ≤ |k + δ| := le_abs'.2 (by omega)
    rw [Pi.tailSymbol_of_notMem fun h => hnF (Finset.mem_coe.1 h)]
    exact Q.norm_inv_mulVec_le_uniform hL hbig _ i

/-! ### `Y₀` -/

/-- The head part of the defect of a residual `r` is at most `y0Head r`. -/
private theorem y0Head_bound (r : Fin L → ℤ → ℚ × ℚ) (l : Fin L) :
    ∑ n ∈ Q.F, ‖∑ i, ∑ k ∈ Q.F, toC (Q.Mh l n i k) * toC (r i k)‖ ≤ Q.y0Head r l := by
  refine sum_le_qsum Q.nodup_headList Q.mem_F
    (g := fun n => cabsU (∑ i, csum Q.headList fun k => cmul (Q.Mh l n i k) (r i k)))
    fun n _ => le_of_eq_of_le (congrArg norm ?_) (norm_le_cabsU _)
  rw [toC_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toC_csum, ← sum_eq_list Q.nodup_headList Q.mem_F]
  simp only [toC_cmul]

/-- The tail part of the defect of a residual `r` is at most `y0Tail r`. -/
private theorem y0Tail_bound (hL : Q.Checks) (r : Fin L → ℤ → ℚ × ℚ) (l : Fin L) :
    ∑ n ∈ headF Q.wRes \ Q.F,
        ‖∑ j, Pi.tailSymbol (Q.F : Set ℤ) Q.μmix n l j * toC (r j n)‖ ≤ Q.y0Tail r l := by
  refine sum_le_qsum (l := Q.resList.filter fun n => !Q.inHead n) ((nodup_idx _).filter _)
    (fun n => ?_) (g := fun n => Q.invBound n (fun j => r j n) l)
    fun n hn => Q.norm_tail_le hL (Finset.mem_sdiff.1 hn).2 _ l
  rw [Finset.mem_sdiff, Finset.mem_Icc, resList, List.mem_filter, mem_idx, Q.mem_F_iff_inHead]
  simp

/-- The mixed residual at the centre through the two tables. -/
private theorem rawF_mix_xBar_tables (hL : Q.Checks) (ε : ℝ) (i : Fin L) (n : ℤ) :
    PolynomialSystem.rawF Q.μmix Q.fmix (Q.gmix ε) Q.xBar i n =
      toC (Q.resAt₀ Q.tables i n) + (ε : ℂ) * toC (Q.resAt₁ Q.tables i n) := by
  rw [Q.rawF_mix_xBar, Q.resAt₀_tables hL, Q.resAt₁_tables hL, resQ₀, resQ₁]
  simp only [toC_csub, toC_zero]
  ring

/-- **`hY₀`**: the defect at the centre is at most `Y₀` for every `|ε| ≤ epsBar`. -/
theorem Y₀_sound (hL : Q.Checks) (hC : Q.ChunkChecks) (ε : ℝ) (hε : |ε| ≤ Q.epsBar) :
    ‖PolynomialSystem.G rowBound Q.F Q.μmix (Q.hd_sound hL) Q.MhOp Q.fmix (Q.gmix ε) Q.xBar‖ ≤
      Q.Y₀ := by
  have he : (0 : ℝ) ≤ Q.epsBar := by exact_mod_cast hL.epsBar_nonneg
  refine PolynomialSystem.norm_G_headMatrix_le rowBound Q.F Q.μmix (Q.hd_sound hL)
    (fun i n j k => toC (Q.Mh i n j k)) Q.fmix (Q.gmix ε) (Q.hμ_sound hL) (headF Q.wRes)
    (fun i n hn => ?_) (fun l => ?_) (by exact_mod_cast hL.Y₀_nonneg)
  · have h : ¬|n| ≤ (Q.wRes : ℤ) := fun h =>
      hn (Finset.mem_union_right _ (Finset.mem_Icc.2 (abs_le.1 h)))
    rw [Q.rawF_mix_xBar_tables hL, resAt₀, resAt₁, ite_eq_right h, ite_eq_right h, toC_zero,
      mul_zero, add_zero]
  · simp only [weight_eq_one, mul_one, Q.rawF_mix_xBar_tables hL]
    refine (add_le_add (Finset.sum_le_sum fun n _ => le_of_eq_of_le (congrArg norm ?_)
      (norm_add_real_mul_le
        (a := ∑ i, ∑ k ∈ Q.F, toC (Q.Mh l n i k) * toC (Q.resAt₀ Q.tables i k))
        (b := ∑ i, ∑ k ∈ Q.F, toC (Q.Mh l n i k) * toC (Q.resAt₁ Q.tables i k)) hε))
      (Finset.sum_le_sum fun n _ => le_of_eq_of_le (congrArg norm ?_)
      (norm_add_real_mul_le
        (a := ∑ j, Pi.tailSymbol (Q.F : Set ℤ) Q.μmix n l j * toC (Q.resAt₀ Q.tables j n))
        (b := ∑ j, Pi.tailSymbol (Q.F : Set ℤ) Q.μmix n l j * toC (Q.resAt₁ Q.tables j n))
        hε))).trans ?_
    · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      refine le_trans ?_ (Rat.cast_le.2 (hC.y0Row l))
      have h₀ := Q.y0Head_bound (Q.resAt₀ Q.tables) l
      have h₁ := Q.y0Head_bound (Q.resAt₁ Q.tables) l
      have t₀ := Q.y0Tail_bound hL (Q.resAt₀ Q.tables) l
      have t₁ := Q.y0Tail_bound hL (Q.resAt₁ Q.tables) l
      rw [y0Row]
      push_cast
      linarith [mul_le_mul_of_nonneg_left h₁ he, mul_le_mul_of_nonneg_left t₁ he]

end SystemFourierLeafQ

end

end RadiiPolynomial.Certification.Fourier.System
