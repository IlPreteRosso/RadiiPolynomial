import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.FromTaylor
import RadiiPolynomial.Applications.IVP.Chebyshev.AnalyticPolynomial
import RadiiPolynomial.Applications.IVP.Taylor.Analytic

/-!
# Taylor solutions in Chebyshev storage at the same time origin

The usual Chebyshev IVP places its initial datum at `-1`. Re-expanding an
unshifted Taylor solution keeps the datum at `0`. Only the positive rows
are common to the two formulations. Recover them from the derivative of
the evaluated series, using the one-sided storage condition for separation.
-/

noncomputable section

open RadiiPolynomial MvPolyBridge Set

namespace ChebyshevIVP

variable {s ρ : PosReal} [Fact (1 ≤ (ρ : ℝ))] {L : ℕ}

/-- The stored cosine coefficients solve the IVP with datum `v` at time zero.
The positive rows are independent of the value at the left endpoint. -/
def IsSolutionAtZero (p : Fin L → CompPoly L) (v : Fin L → ℝ) (b : XCheb ρ L) : Prop :=
  (∀ i n, (b i).toSeq (Int.negSucc n) = 0) ∧ (∀ i, (b i).eval 0 = v i) ∧
    ∀ i n, chebyshevIvpCoeffs (banachField p) (fun j => (b j).eval (-1)) b i (n + 1) = 0

/-- In the nonnegative slots a primitive is determined up to its constant.
The derivative is needed only in the open interval. -/
private theorem primitive_rows {b c : l1Chebyshev ρ}
    (hs : ∀ n, b.toSeq (Int.negSucc n) = 0)
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt b.eval (c.eval t) t) (n : ℕ) :
    b.toSeq (↑(n + 1 : ℕ)) = (chebyshevIntegrate c).toSeq (↑(n + 1 : ℕ)) := by
  let k := b.eval (-1) - (chebyshevIntegrate c).eval (-1)
  have he : b = chebyshevIntegrate c + k • 1 := by
    apply l1Chebyshev.eq_of_eval_eq hs
    · intro j
      rw [l1Chebyshev.toSeq_add, l1Chebyshev.toSeq_smul, l1Chebyshev.toSeq_one,
        ite_eq_right (by omega), mul_zero, add_zero, chebyshevIntegrate,
        l1Chebyshev.toSeq_neg, chebyshevShiftDiv_toSeq_negSucc, neg_zero]
    intro t ht
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((l1Chebyshev.continuousOn_eval b).mono (Icc_subset_Icc_right ht.2))
      (fun x hx => hd x ⟨hx.1, hx.2.trans_le ht.2⟩)
      (((l1Chebyshev.continuousOn_eval c).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    rw [integral_eval c ht] at hi
    rw [l1Chebyshev.eval_add _ _ (abs_le.mpr ht), l1Chebyshev.eval_smul,
      l1Chebyshev.eval_one, mul_one]
    unfold k
    linarith
  rw [he, l1Chebyshev.toSeq_add, l1Chebyshev.toSeq_smul, l1Chebyshev.toSeq_one,
    ite_eq_right (by omega), mul_zero, add_zero]

/-- In the one-sided convention, the positive rows are equivalent to the
physical differential equation. A negative storage slot is invisible to evaluation. -/
theorem isSolutionAtZero_iff {p : Fin L → CompPoly L} {v : Fin L → ℝ} {b : XCheb ρ L} :
    IsSolutionAtZero p v b ↔
      (∀ i n, (b i).toSeq (Int.negSucc n) = 0) ∧ x_sol b 0 = v ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (x_sol b) (IVP.vectorField p (x_sol b t)) t := by
  constructor
  · rintro ⟨hs, h0, h⟩
    have hr : ∀ i n, chebyshevIvpCoeffs (banachField p) (fun j => (b j).eval (-1)) b i n = 0 := by
      rintro i (_ | n)
      · rw [chebyshevIvpCoeffs_zero_eq_eval, sub_self]
      · exact h i n
    exact ⟨hs, funext h0, (solves_ODE_of_F_zero (banachField p) _ b (IVP.vectorField p)
      (fun i _ ht => CompPoly.Chebyshev.eval_eval (p i) b (abs_le.mpr ht)) hr).2.2.2⟩
  · rintro ⟨hs, h0, hd⟩
    refine ⟨hs, congrFun h0, fun i n => ?_⟩
    have he := primitive_rows (c := banachField p b i) (hs i) (fun t ht => by
      rw [banachField, CompPoly.Chebyshev.eval_eval _ _ (abs_le.mpr (Ioo_subset_Icc_self ht))]
      exact (hasDerivAt_pi.mp (hd t ht)) i) n
    rw [chebyshevIvpCoeffs, he, chebyshevIntegrate_toSeq_succ]
    rw [Nat.cast_succ (R := ℝ)]
    field_simp
    ring

/-- Uniqueness in the whole stored class. In particular a competitor need not
come from a Taylor expansion or satisfy a coefficient error estimate. -/
theorem IsSolutionAtZero.unique {p : Fin L → CompPoly L} {v : Fin L → ℝ}
    {b c : XCheb ρ L} (hb : IsSolutionAtZero p v b) (hc : IsSolutionAtZero p v c) :
    b = c := by
  obtain ⟨sb, tb, db⟩ := isSolutionAtZero_iff.mp hb
  obtain ⟨sc, tc, dc⟩ := isSolutionAtZero_iff.mp hc
  have hs : IVP.IsBallSolution (ν := 1) p v (2 * ‖c‖) (x_sol c) := by
    refine ⟨tc, fun t ht => ?_, dc⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    exact (l1Chebyshev.abs_eval_le_two_mul_norm (c i)
      (abs_le.mpr (Ioo_subset_Icc_self ht))).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm c i) (by norm_num))
  have hx := hs.eqOn tb db
  funext i
  apply l1Chebyshev.eq_of_eval_eq (sb i) (sc i)
  have h : EqOn (b i).eval (c i).eval (Ioo (-1 : ℝ) 1) := fun _ ht => congrFun (hx ht) i
  apply h.of_subset_closure (l1Chebyshev.continuousOn_eval _)
    (l1Chebyshev.continuousOn_eval _) Ioo_subset_Icc_self
  rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]

/-- Re-expand a polynomial Taylor IVP without changing its independent variable.
The differential equation and initial value pass through evaluation. -/
theorem toChebyshev_solution {p : Fin L → CompPoly L} {v : Fin L → ℝ}
    {a : XL1 s L} (h : ((ρ : ℝ) + (ρ : ℝ)⁻¹) / 2 ≤ (s : ℝ))
    (ha : ∀ i n, IVP.ivpCoeffs (IVP.banachField p) v a i n = 0) :
    IsSolutionAtZero p v (l1Weighted.toChebyshev h ∘ a) := by
  have e : EqOn (x_sol (l1Weighted.toChebyshev h ∘ a)) (IVP.x_analytic a) (Icc (-1 : ℝ) 1) :=
    fun t ht => funext fun i => l1Weighted.eval_toChebyshev h (a i) t (abs_le.mpr ht)
  have hsol := IVP.x_analytic_isBallSolution_of_rows p v (a := a) le_rfl ha
  refine isSolutionAtZero_iff.mpr ⟨fun i => l1Weighted.toChebyshev_negSucc h (a i),
    (e (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)).trans hsol.init, fun t ht => ?_⟩
  rw [e (Ioo_subset_Icc_self ht)]
  have ht' := (abs_lt.mp ((abs_lt.mpr ht).trans_le (l1Weighted.one_le_of_chebyshev_weight h)))
  exact (hsol.solves t ht').congr_of_eventuallyEq
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, Icc_mem_nhds ht.1 ht.2, fun _ ha' => e ha'⟩)

/-- A Taylor enclosure yields a stored cosine enclosure of the same radius.
Only the source solution must admit a Taylor expansion. Uniqueness is obtained
from the equation and the value at zero, not from a reverse coefficient map. -/
theorem transfer_enclosure {p : Fin L → CompPoly L} {v : Fin L → ℝ}
    {a centre : XL1 s L} {r : ℝ} (h : ((ρ : ℝ) + (ρ : ℝ)⁻¹) / 2 ≤ (s : ℝ))
    (ha : ∀ i n, IVP.ivpCoeffs (IVP.banachField p) v a i n = 0)
    (he : a ∈ Metric.closedBall centre r) :
    ∃ b : XCheb ρ L, IsSolutionAtZero p v b ∧
      (∀ c, IsSolutionAtZero p v c → c = b) ∧
      b ∈ Metric.closedBall (l1Weighted.toChebyshev h ∘ centre) r ∧
      EqOn (x_sol b) (IVP.x_analytic a) (Icc (-1 : ℝ) 1) := by
  have hb := toChebyshev_solution h ha
  refine ⟨_, hb, fun _ hc => hc.unique hb, ?_,
    fun t ht => funext fun i => l1Weighted.eval_toChebyshev h (a i) t (abs_le.mpr ht)⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at he ⊢
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans he)).mpr fun i => ?_
  change ‖l1Weighted.toChebyshev h (a i) - l1Weighted.toChebyshev h (centre i)‖ ≤ r
  rw [← map_sub]
  exact (l1Weighted.norm_toChebyshev_le h _).trans ((norm_le_pi_norm (a - centre) i).trans he)

end ChebyshevIVP

end
