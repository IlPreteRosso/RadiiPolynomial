import RadiiPolynomial.Applications.IVP.HeadData
import RadiiPolynomial.Certification.Rational.Grid

/-! Soundness of finite defect checks on executable IVP head data.
The same clause and cast proof serve both state geometries. -/

open RadiiPolynomial RadiiPolynomial.Certification.Rational

namespace IVP.HeadData

variable {L N : ℕ} [NeZero L]

/-- Check the exact weighted norm of the finite defect. -/
abbrev ChecksZ₀ (q : HeadData L N) (Z₀ : ℚ) : Prop :=
  DefectExact L N q.A_col q.DF_col q.ν_q Z₀

/-- Check the defect at the chosen slot and grid denominator. -/
abbrev ChecksZ₀By (q : HeadData L N) (s : Z₀Slot) (S : ℕ) (Z₀ : ℚ) : Prop :=
  DefectBy L N q.A_col q.DF_col q.ν_q s S Z₀

/-- Directly decidable exact-columns clause. This is the `.exactCols` branch
of `ChecksZ₀By` and preserves exact zeros on the chosen grid. -/
abbrev ChecksZ₀ExactCols (q : HeadData L N) (S : ℕ) (Z₀ : ℚ) : Prop :=
  DefectRound L N q.A_col q.DF_col q.ν_q S Z₀

theorem Z₀_sound (q : HeadData L N) {ν : PosReal} (hν : (ν : ℝ) = (q.ν_q : ℝ))
    (t : ReciprocalTail N) {Z₀ : ℚ} (h : q.ChecksZ₀ Z₀) :
    finiteBlockMatrixNorm ν (q.defect t).finBlock ≤ (Z₀ : ℝ) :=
  finiteBlockMatrixNorm_defect_le_of_Q _ _ q.A_col q.DF_col q.ν_q
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hν h

theorem defectBy_sound (q : HeadData L N) {ν : PosReal} (hν : (ν : ℝ) = (q.ν_q : ℝ))
    (t : ReciprocalTail N) (s : Z₀Slot) (S : ℕ) {Z₀ : ℚ} (h : q.ChecksZ₀By s S Z₀) :
    finiteBlockMatrixNorm ν (q.defect t).finBlock ≤ (Z₀ : ℝ) :=
  q.Z₀_sound hν t (RadiiPolynomial.Certification.Rational.defectBy_sound s S h)

end IVP.HeadData
