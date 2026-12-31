import RadiiPolynomial.Applications.IVP.Chebyshev.AnalyticPolynomial
import RadiiPolynomial.Applications.IVP.Chebyshev.Analyticity

/-!
# Physical enclosures from Chebyshev coefficient rows

The centre has only nonnegative storage slots. Its stored norm therefore counts each slot
once. The factor for physical evaluation accounts for the reflected positive modes.
These two quantities give a trajectory bound and an error against the centre polynomial
for the same coefficient witness, independently of how its ball was certified.
-/

open RadiiPolynomial MvPolyBridge Set Metric

namespace ChebyshevIVP

variable {L N : ℕ}

/-- Bound for storage-to-function evaluation on the closed interval. -/
def evaluationFactorQ (ρ : ℚ) : ℚ := if 2 ≤ ρ then 1 else 2

/-- Maximum of the weighted component sums in the original storage norm. -/
def storedNormQ [NeZero L] (N : ℕ) (c : Fin L → Array ℚ) (ρ : ℚ) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty fun i =>
    ∑ k : Fin (N + 1), |(c i).getD k 0| * ρ ^ k.val

/-- Uniform bound on the trajectory of a point in the coefficient ball. -/
def trajectoryCapQ [NeZero L] (N : ℕ) (c : Fin L → Array ℚ) (ρ r : ℚ) : ℚ :=
  evaluationFactorQ ρ * (storedNormQ N c ρ + r)

namespace ChebyshevData

variable {ν : PosReal} [Fact (1 ≤ (ν : ℝ))] (d : ChebyshevData ν L N)

private theorem norm_component (i : Fin L) :
    ‖d.abar i‖ =
      ((∑ k : Fin (N + 1), |(d.abar_Q i).getD k 0| * d.ν_q ^ k.val : ℚ) : ℝ) := by
  rw [lpOneAlg.norm_eq_natFinSum_of_finSupp _ N (fun _ => rfl)
    (fun n hn => by
      rw [l1Chebyshev.norm_fiber, d.abar_toSeq_eq, d.toHeadData.abar_Q_getD_eq_zero i _ hn]
      simp)]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [l1Chebyshev.norm_fiber, d.abar_toSeq_eq, d.hν, Int.natAbs_natCast]

variable [NeZero L]

/-- Exact readback of the stored norm, before any physical evaluation. -/
theorem norm_abar_eq_storedNormQ : ‖d.abar‖ = (storedNormQ N d.abar_Q d.ν_q : ℝ) := by
  let g (i : Fin L) := ∑ k : Fin (N + 1), |(d.abar_Q i).getD k 0| * d.ν_q ^ k.val
  have he (i : Fin L) : ‖d.abar i‖ = (g i : ℝ) := d.norm_component i
  have upper (i : Fin L) : ‖d.abar i‖ ≤ (storedNormQ N d.abar_Q d.ν_q : ℝ) := by
    rw [he]
    exact Rat.cast_le.mpr (Finset.le_sup' g (Finset.mem_univ i))
  refine le_antisymm ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (upper 0))).mpr upper) ?_
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  rw [storedNormQ, hi, ← he]
  exact norm_le_pi_norm d.abar i

omit [NeZero L] in
/-- The uniform factor uses the stored weight and needs no symmetry hypothesis. -/
theorem norm_eval_le (t : ℝ) (ht : |t| ≤ 1) :
    ‖(l1Chebyshev.evalAtCLM t ht : l1Chebyshev ν →L[ℝ] ℝ)‖ ≤
      (evaluationFactorQ d.ν_q : ℝ) := by
  rw [evaluationFactorQ]
  split
  · rename_i h
    rw [Rat.cast_one]
    exact l1Chebyshev.norm_evalAtCLM_le_of_two_le (by rw [d.hν]; exact_mod_cast h) t ht
  rw [Rat.cast_ofNat]
  exact l1Chebyshev.norm_evalAtCLM_le t ht

/-- Interpret the same witness that solved the raw coefficient equations. This
includes an exact centre at radius zero. The computed ball bounds just the certified
trajectory. A competing solution needs no ball or analyticity hypothesis. -/
theorem physical_of_rows (f : Fin L → CompPoly L) (p : Fin L → ℝ)
    {x : XCheb ν L} {r : ℚ} (hball : x ∈ closedBall d.abar (r : ℝ))
    (hrows : ∀ l k, chebyshevIvpCoeffs (banachField f) p x l k = 0) :
    IsSolution (IVP.vectorField f) p (trajectoryCapQ N d.abar_Q d.ν_q r : ℝ) (x_sol x) ∧
    (1 < (ν : ℝ) → AnalyticOnNhd ℝ (x_sol x) (Icc (-1 : ℝ) 1)) ∧
    (∀ g : ℝ → Fin L → ℝ, g (-1) = p → ContinuousOn g (Icc (-1 : ℝ) 1) →
      (∀ t ∈ Ico (-1 : ℝ) 1, HasDerivWithinAt g (IVP.vectorField f (g t)) (Ici t) t) →
        EqOn g (x_sol x) (Icc (-1 : ℝ) 1)) ∧
    ∀ t ∈ Icc (-1 : ℝ) 1, ∀ i, |x_sol x t i - x_sol d.abar t i| ≤
      (evaluationFactorQ d.ν_q * r : ℚ) := by
  let K : NNReal := ⟨(evaluationFactorQ d.ν_q : ℝ), by unfold evaluationFactorQ; split <;> norm_num⟩
  have h := d.x_sol_isSolution_of_compPoly_of_rows_of_evalBound f p K d.norm_eval_le hball hrows
    (R := (trajectoryCapQ N d.abar_Q d.ν_q r : ℝ)) (by
      rw [trajectoryCapQ, Rat.cast_mul, Rat.cast_add, d.norm_abar_eq_storedNormQ]
      exact le_rfl)
  refine ⟨h, fun hν => analyticOnNhd_x_sol hν _, fun _ => h.eqOn_of_compPoly, ?_⟩
  intro t ht i
  let E : l1Chebyshev ν →L[ℝ] ℝ := l1Chebyshev.evalAtCLM t (abs_le.mpr ht)
  rw [Rat.cast_mul]
  change ‖E (x i) - E (d.abar i)‖ ≤ _
  rw [← map_sub]
  exact E.le_of_opNorm_le_of_le (d.norm_eval_le t (abs_le.mpr ht))
    ((norm_le_pi_norm (x - d.abar) i).trans (mem_closedBall_iff_norm.mp hball))

end ChebyshevData

end ChebyshevIVP
