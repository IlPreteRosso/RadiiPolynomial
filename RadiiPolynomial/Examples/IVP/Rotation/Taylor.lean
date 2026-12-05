import RadiiPolynomial.Certification.IVP.Taylor
import RadiiPolynomial.Applications.IVP.Taylor.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rotation in Taylor coefficients

Validate the coupled IVP `u' = -v`, `v' = u` with `(u,v)(0) = (1,0)`
in two real weighted ℓ¹ coefficient spaces of weight `1/4`, with the maximum
of the two norms. The centre uses terms through degree four. The public
Taylor interface builds and checks the finite inverse and comparison columns.
After finding the coefficient root, open-interval ODE uniqueness identifies
its trajectory with `(cos t, sin t)`.
-/

open RadiiPolynomial MvPolyBridge Set

namespace Rotation.Taylor

/-- The system is written with coordinate zero for u and coordinate one for v. -/
def field : Fin 2 → CompPoly 2 := ![.neg (.X 1), .X 0]

def initialQ : Fin 2 → ℚ := ![1, 0]

def centerQ : Fin 2 → Array ℚ :=
  ![#[1, 0, -1 / 2, 0, 1 / 24], #[0, 1, 0, -1 / 6, 0]]

theorem center_size (i : Fin 2) : (centerQ i).size = 4 + 1 := by
  fin_cases i <;> rfl

def input : IVP.HeadData 2 4 :=
  IVP.HeadData.forTaylor 4 field (IVP.HeadData.taylorInverseColumns 4 field centerQ)
    centerQ (1 / 4) center_size

noncomputable def weight : PosReal := ⟨1 / 4, by norm_num⟩
theorem weight_eq : (weight : ℝ) = (input.ν_q : ℝ) := by
  change (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ)
  norm_num

noncomputable def data : IVP.TaylorData weight 2 4 := input.taylor weight weight_eq

/-- The finite residual has one nonzero returned coefficient: −1/120
in degree five of the second row. Its weighted mass is 1/122880. -/
def bounds : IVP.TaylorCertQ := ⟨1 / 122880, 0, 1 / 20, 0, 1 / 10000⟩

theorem center_coeff (i : Fin 2) (n : ℕ) :
    (data.abar i).toSeq n = ((centerQ i).getD n 0 : ℚ) := by
  exact l1Weighted.toSeq_ofRatArray (centerQ i) n

theorem comparison_agrees : input.TaylorJacobianAgrees field :=
  IVP.HeadData.forTaylor_agrees 4 field _ centerQ (1 / 4) center_size

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem checks : bounds.Checks input field initialQ .exactCols 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · change Certification.Rational.DefectBy 2 4 input.A_col input.DF_col input.ν_q .exactCols 1 bounds.Z₀
    unfold Certification.Rational.DefectBy
    decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel
  · norm_num [bounds]
  · norm_num [bounds]

def initial : Fin 2 → ℝ := fun i => (initialQ i : ℝ)

theorem returned_zero_and_detection :
    (∃! a, a ∈ Metric.closedBall data.abar (1 / 10000 : ℝ) ∧
      data.G (IVP.banachField field) initial a = 0) ∧
    ∀ a : XL1 weight 2, data.G (IVP.banachField field) initial a = 0 ↔
      ∀ (i : Fin 2) (n : ℕ), IVP.ivpCoeffs (IVP.banachField field) initial a i n = 0 := by
  have h := bounds.certify input weight_eq field initialQ .exactCols 1 comparison_agrees checks
  dsimp only at h
  have hrad : (bounds.r₀ : ℝ) = 1 / 10000 := by norm_num [bounds]
  rw [hrad] at h
  exact h

/-- Read the generic raw recurrence as actual coupled scalar rows. -/
theorem raw_rotation_rows (a : XL1 weight 2) :
    (∀ (i : Fin 2) (n : ℕ), IVP.ivpCoeffs (IVP.banachField field) initial a i n = 0) ↔
      (a 0).toSeq 0 = 1 ∧ (a 1).toSeq 0 = 0 ∧
        ∀ n : ℕ, ((n : ℝ) + 1) * (a 0).toSeq (n + 1) = -(a 1).toSeq n ∧
          ((n : ℝ) + 1) * (a 1).toSeq (n + 1) = (a 0).toSeq n := by
  constructor
  · intro h
    have h₀ : (a 0).toSeq 0 = 1 := by
      simpa [IVP.ivpCoeffs, initial, initialQ, sub_eq_zero] using h 0 0
    have h₁ : (a 1).toSeq 0 = 0 := by
      simpa [IVP.ivpCoeffs, initial, initialQ, sub_eq_zero] using h 1 0
    exact ⟨h₀, h₁,
      fun n => ⟨sub_eq_zero.mp (h 0 (n + 1)), sub_eq_zero.mp (h 1 (n + 1))⟩⟩
  · rintro ⟨h₀, h₁, h⟩ i (_ | n) <;> fin_cases i
    · change IVP.ivpCoeffs (IVP.banachField field) initial a 0 0 = 0
      simpa [IVP.ivpCoeffs, initial, initialQ, sub_eq_zero] using h₀
    · change IVP.ivpCoeffs (IVP.banachField field) initial a 1 0 = 0
      simpa [IVP.ivpCoeffs, initial, initialQ, sub_eq_zero] using h₁
    · exact sub_eq_zero.mpr (h n).1
    · exact sub_eq_zero.mpr (h n).2

/-- The raw coefficient equations and the returned problem have the same zeros,
with the same uniqueness region in the actual weighted product norm. -/
theorem raw_zero_unique :
    ∃! a : XL1 weight 2, a ∈ Metric.closedBall data.abar (1 / 10000 : ℝ) ∧
      ∀ (i : Fin 2) (n : ℕ), IVP.ivpCoeffs (IVP.banachField field) initial a i n = 0 := by
  let ⟨hex, hdetect⟩ := returned_zero_and_detection
  obtain ⟨a, ⟨ha, hG⟩, hu⟩ := hex
  exact ⟨a, ⟨ha, (hdetect a).mp hG⟩, fun b hb => hu b ⟨hb.1, (hdetect b).mpr hb.2⟩⟩

/-- The rotation vector field is globally 1-Lipschitz for the sup product norm. -/
theorem field_lipschitz : LipschitzWith 1 (IVP.vectorField field) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).mpr ?_
  intro i
  have h := (dist_pi_le_iff dist_nonneg).mp (le_refl (dist x y))
  fin_cases i
  · change dist (-x 1) (-y 1) ≤ dist x y
    rw [dist_neg_neg]
    exact h 1
  · exact h 0

def domain : Set ℝ := Ioo (-(1 / 4 : ℝ)) (1 / 4)

noncomputable def reference (t : ℝ) : Fin 2 → ℝ := ![Real.cos t, Real.sin t]

theorem reference_solves (t : ℝ) :
    HasDerivAt reference (IVP.vectorField field (reference t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t

theorem reference_initial : reference 0 = initial := by
  ext i
  fin_cases i
  · change Real.cos 0 = ((1 : ℚ) : ℝ)
    simp
  · change Real.sin 0 = ((0 : ℚ) : ℝ)
    simp

/-- Uniqueness on the open interval among all real differentiable competitors with
the same initial value. The Lipschitz region is the whole vector space. -/
theorem physical_uniqueness {g h : ℝ → Fin 2 → ℝ}
    (hg : ∀ t ∈ domain, HasDerivAt g (IVP.vectorField field (g t)) t)
    (hh : ∀ t ∈ domain, HasDerivAt h (IVP.vectorField field (h t)) t)
    (hinit : g 0 = h 0) : EqOn g h domain := by
  apply ODE_solution_unique_of_mem_Ioo
    (v := fun _ => IVP.vectorField field)
    (s := fun _ => (Set.univ : Set (Fin 2 → ℝ))) (K := 1)
  · exact fun _ _ => field_lipschitz.lipschitzOnWith
  · change -(1 / 4 : ℝ) < (0 : ℝ) ∧ (0 : ℝ) < 1 / 4
    norm_num
  · exact fun t ht => ⟨hg t ht, Set.mem_univ _⟩
  · exact fun t ht => ⟨hh t ht, Set.mem_univ _⟩
  · exact hinit

/-- The single coefficient witness satisfies both raw and returned equations
and realizes the specified real IVP on |t| < 1/4. -/
theorem certified_rotation :
    ∃ a : XL1 weight 2, a ∈ Metric.closedBall data.abar (1 / 10000 : ℝ) ∧
      data.G (IVP.banachField field) initial a = 0 ∧
      (∀ (i : Fin 2) (n : ℕ), IVP.ivpCoeffs (IVP.banachField field) initial a i n = 0) ∧
      IVP.x_analytic a 0 0 = 1 ∧ IVP.x_analytic a 0 1 = 0 ∧
      (∀ t : ℝ, |t| < 1 / 4 →
        HasDerivAt (fun s => IVP.x_analytic a s 0) (-IVP.x_analytic a t 1) t ∧
        HasDerivAt (fun s => IVP.x_analytic a s 1) (IVP.x_analytic a t 0) t) ∧
      EqOn (IVP.x_analytic a) reference domain := by
  let ⟨hex, hdetect⟩ := returned_zero_and_detection
  obtain ⟨a, ⟨ha, hG⟩, _⟩ := hex
  have hrows := (hdetect a).mp hG
  have hsol := IVP.x_analytic_isBallSolution_of_rows field initial
    (norm_le_of_mem_closedBall ha) hrows
  have hs (t : ℝ) (ht : t ∈ domain) :
      HasDerivAt (IVP.x_analytic a) (IVP.vectorField field (IVP.x_analytic a t)) t :=
    hsol.solves t ht
  refine ⟨a, ha, hG, hrows, ?_, ?_, ?_, ?_⟩
  · simpa [initial, initialQ] using congrFun hsol.init 0
  · simpa [initial, initialQ] using congrFun hsol.init 1
  · intro t ht
    have hd := hasDerivAt_pi.mp (hs t (abs_lt.mp ht))
    exact ⟨hd 0, hd 1⟩
  · exact physical_uniqueness hs (fun t _ => reference_solves t)
      (hsol.init.trans reference_initial.symm)

end Rotation.Taylor
