import RadiiPolynomial.Certification.IVP.Chebyshev.QLayer
import RadiiPolynomial.Certification.IVP.HeadData

/-!
# Chebyshev certification adapter: `Y₀`, `Z₀` and `‖S(ā)‖`

Exact rational bridges for the Chebyshev residual and the norm of the symmetrized centre.
The shared IVP head module handles the finite defect.
-/

open scoped BigOperators Topology
open RadiiPolynomial MvPolyBridge RadiiPolynomial.Certification.Rational

namespace ChebyshevIVP

namespace ChebyshevData

/-! ### Bridges -/

section Bridges

variable {ν : PosReal} {L N : ℕ} [NeZero L] [Fact (1 ≤ (ν : ℝ))]

omit [NeZero L] in
theorem one_le_ν_q (d : ChebyshevData ν L N) : 1 ≤ d.ν_q := by
  have h : (1 : ℝ) ≤ (d.ν_q : ℝ) := d.hν ▸ (Fact.out : (1 : ℝ) ≤ ν)
  exact_mod_cast h

/-! #### Y₀ -/

omit [NeZero L] [Fact (1 ≤ (ν : ℝ))] in
theorem ivpCoeffsQ_support (d : ChebyshevData ν L N) (f : Fin L → CompPoly L)
    (p_q : Fin L → ℚ) (l : Fin L) (n : ℕ) (hn : MY f d.abar_Q N < n) :
    compPolyIvpCoeffsQ f d.abar_Q p_q l n = 0 := by
  have hsb : (f l).laurentRadius (fun i => (d.abar_Q i).size) ≤ radiusF f d.abar_Q :=
    Finset.le_sup (f := fun l => (f l).laurentRadius (fun i => (d.abar_Q i).size))
      (Finset.mem_univ l)
  unfold MY at hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [compPolyIvpCoeffsQ]
  rw [d.toHeadData.abar_Q_getD_eq_zero l (m + 1) (by omega),
    CompPoly.evalChebCoeff_eq_zero_of_radius_lt _ _ _ (by simp; omega),
    CompPoly.evalChebCoeff_eq_zero_of_radius_lt _ _ _ (by simp; omega)]
  ring

/-- `Y₀` from one exact-ℚ check per component. -/
theorem Y₀_le_of_Q (d : ChebyshevData ν L N) (f : Fin L → CompPoly L)
    (p : Fin L → ℝ) (p_q : Fin L → ℚ) (hp : ∀ l, p l = (p_q l : ℝ)) {Y₀ : ℚ}
    (hle : ∀ l, Y₀Q N d.A_col d.abar_Q d.ν_q f p_q l ≤ Y₀) :
    ‖d.G (banachField f) p d.abar‖ ≤ (Y₀ : ℝ) := by
  have hpf : p = fun j => (p_q j : ℝ) := funext hp
  subst hpf
  set M := MY f d.abar_Q N
  have hF : ∀ l n, chebyshevIvpCoeffs (banachField f) (fun j => (p_q j : ℝ)) d.abar l n =
      (compPolyIvpCoeffsQ f d.abar_Q p_q l n : ℝ) :=
    fun l n => d.ivpCoeffs_abar_eq_cast_of_compPoly f p_q l n
  have hY0 : (0 : ℝ) ≤ (Y₀ : ℝ) := by
    have : 0 ≤ Y₀Q N d.A_col d.abar_Q d.ν_q f p_q 0 := Finset.sum_nonneg fun n _ =>
      mul_nonneg (abs_nonneg _) (pow_nonneg d.toAtWeight.ν_q_pos.le _)
    exact_mod_cast this.trans (hle 0)
  refine (pi_norm_le_iff_of_nonneg hY0).mpr fun l => ?_
  rw [lpOneAlg.norm_eq_natFinSum_of_finSupp
    (d.G (banachField f) (fun j => (p_q j : ℝ)) d.abar l) M
    (fun m => rfl)
    (fun n hn => by
      show ‖FiberTrivialization.equiv (E := ScaledRealZ ν) (↑n)
        (d.approxInverse.action
          (chebyshevIvpCoeffs (banachField f) (fun j => (p_q j : ℝ)) d.abar) l n)‖ = 0
      rw [SystemBlockDiagData.action_tail _ _ _ _ (show N < n by
          simp only [M, MY] at hn; omega),
        hF, ivpCoeffsQ_support d f p_q l n hn]
      simp)]
  refine le_of_eq_of_le ?_ (by exact_mod_cast hle l :
    ((Y₀Q N d.A_col d.abar_Q d.ν_q f p_q l : ℚ) : ℝ) ≤ Y₀)
  unfold Y₀Q
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  show ‖FiberTrivialization.equiv (E := ScaledRealZ ν) (↑(n : ℕ))
    (d.approxInverse.action
      (chebyshevIvpCoeffs (banachField f) (fun j => (p_q j : ℝ)) d.abar) l n)‖ = _
  rw [ScaledRealZ.norm_equiv_apply,
    d.approxInverse.action_eq_blockActionQ (fun l j k => d.A_col l j k.val)
      (fun _ n => (2 * (n : ℚ))⁻¹) (fun l j k i => rfl)
      (fun l n hn => by rw [d.htail_diag_inv l n hn]; push_cast; simp only [one_div])
      _ _ hF l n, d.hν]
  simp

/-! #### `‖S(ā)‖` -/

omit [NeZero L] in
/-- `‖S(ā_i)‖` is the exact rational `SnormQ`. -/
theorem norm_symmetrize_abar_eq (d : ChebyshevData ν L N) (i : Fin L) :
    ‖l1Chebyshev.symmetrize (d.abar i)‖ = (SnormQ N d.abar_Q d.ν_q i : ℝ) := by
  have hS : ∀ k : ℤ, l1Chebyshev.toSeq (l1Chebyshev.symmetrize (d.abar i)) k =
      ((d.abar_Q i).getD k.natAbs 0 : ℝ) := fun k => by
    rw [l1Chebyshev.symmetrize_toSeq, d.abar_toSeq_eq]
  rw [lpOneAlg.norm_eq_bilatFinSum _ N
    (fun n hn => by
      rw [l1Chebyshev.norm_fiber, hS, d.toHeadData.abar_Q_getD_eq_zero i _ (by simpa using hn)]
      simp)
    (fun n hn => by
      rw [l1Chebyshev.norm_fiber, hS, d.toHeadData.abar_Q_getD_eq_zero i _ (by
        simp [Int.natAbs_negSucc]; omega)]
      simp)]
  unfold SnormQ
  push_cast
  congr 1
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [l1Chebyshev.norm_fiber, hS, d.hν]
    simp
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [l1Chebyshev.norm_fiber, hS, d.hν,
      show (Int.negSucc (n : ℕ)).natAbs = (n : ℕ) + 1 from rfl]

omit [NeZero L] in
/-- Read a checked rational component cap in the symmetrized norm. -/
theorem norm_symmetrize_abar_le_of_Q (d : ChebyshevData ν L N) (i : Fin L) {R : ℚ}
    (hR : SnormQ N d.abar_Q d.ν_q i ≤ R) :
    ‖l1Chebyshev.symmetrize (d.abar i)‖ ≤ (R : ℝ) := by
  rw [d.norm_symmetrize_abar_eq]
  exact_mod_cast hR

omit [NeZero L] in
/-- The same cap bounds the stored centre, whose negative slots vanish. -/
theorem norm_abar_apply_le_of_Q (d : ChebyshevData ν L N) (i : Fin L) {R : ℚ}
    (hR : SnormQ N d.abar_Q d.ν_q i ≤ R) : ‖d.abar i‖ ≤ (R : ℝ) :=
  (d.norm_abar_le_norm_symmetrize i).trans (d.norm_symmetrize_abar_le_of_Q i hR)

omit [NeZero L] in
/-- Price the centre using the symmetrized cap and the displacement using
the operator norm bound of the physical evaluator. -/
theorem abs_eval_le_of_mem_abar_ball_of_Q (d : ChebyshevData ν L N)
    {a : XCheb ν L} {r t K : ℝ} (ht : |t| ≤ 1)
    (hK : ‖(l1Chebyshev.evalAtCLM t ht : l1Chebyshev ν →L[ℝ] ℝ)‖ ≤ K)
    (ha : a ∈ Metric.closedBall d.abar r) (i : Fin L) {R : ℚ}
    (hR : SnormQ N d.abar_Q d.ν_q i ≤ R) :
    |l1Chebyshev.eval (a i) t| ≤ (R : ℝ) + K * r := by
  let E : l1Chebyshev ν →L[ℝ] ℝ := l1Chebyshev.evalAtCLM t ht
  change ‖E (a i)‖ ≤ _
  have hcentre : ‖E (d.abar i)‖ ≤ (R : ℝ) :=
    (l1Chebyshev.abs_eval_le_norm_symmetrize (d.abar i) ht).trans
      (d.norm_symmetrize_abar_le_of_Q i hR)
  have hoffset : ‖a i - d.abar i‖ ≤ r :=
    (norm_le_pi_norm (a - d.abar) i).trans (by simpa [dist_eq_norm] using ha)
  have hKn : 0 ≤ K := (norm_nonneg E).trans hK
  have hE : ‖E (a i - d.abar i)‖ ≤ K * r :=
    ((E.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hK (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left hoffset hKn)
  rw [← sub_add_cancel (a i) (d.abar i), map_add]
  exact (norm_add_le _ _).trans (by simpa only [add_comm] using add_le_add hE hcentre)

end Bridges

end ChebyshevData

end ChebyshevIVP
