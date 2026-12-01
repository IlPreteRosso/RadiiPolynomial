import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadTransfer
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.NearDirection
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CompactHeadInputProof
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.RawDerivativeBound

/-! The signed compact finite-head bound transfers to the actual
archived matrix and the unrounded input column. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem rawHeadColumn_apply (q : Fin nearColumnCount) :
    rawHeadColumn q=roundedRawDerivative (nearDirection q) := by
  rcases he : nearLayout[q.val]! with ⟨j,k⟩
  simp [rawHeadColumn,nearDirection,he]

private theorem phaseRaw_le_one :
    ‖rawDerivative regeneratedAmbient-roundedRawDerivative‖ ≤ 1 := by
  refine phaseRawError.trans ?_
  have hRat : (((30:ℚ)*totalPhaseBudget/(2*(2:ℚ)^80):ℚ):ℝ) ≤ ((1/10^12:ℚ):ℝ) :=
    Rat.cast_le.mpr totalPhase_small
  push_cast at hRat
  have hb : 30*((totalPhaseBudget:ℝ)*delayError) ≤ (1/10^12:ℝ) := by
    simpa only [delayError,RadiiPolynomial.Examples.Marchal.Internal.Residual.scaleNat,Nat.cast_pow,Nat.cast_ofNat,
      div_eq_mul_inv,mul_assoc,one_mul] using hRat
  linarith

theorem norm_roundedRawDerivative_le : ‖roundedRawDerivative‖ ≤ 14001 := by
  have hs : roundedRawDerivative =
      rawDerivative regeneratedAmbient-(rawDerivative regeneratedAmbient-roundedRawDerivative) := by
    abel
  conv_lhs => rw [hs]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_rawDerivative_le _ (by norm_num))
    phaseRaw_le_one).trans (by norm_num))

theorem norm_rawHeadColumn_le (q : Fin nearColumnCount) : ‖rawHeadColumn q‖ ≤ 14001*nearWeight q := by
  rw [rawHeadColumn_apply]
  exact (roundedRawDerivative.le_of_opNorm_le norm_roundedRawDerivative_le _).trans
    (mul_le_mul_of_nonneg_left (norm_nearDirection_le q) (by norm_num))

private theorem norm_archivedHeadDefect_of_compact
    (x : Ambient) (u v : Head) (W : ℝ) (hW : 1≤W) (hx : ‖x‖≤14001*W)
    (hSigned : ‖compactHeadApply v-u‖≤W/4)
    (hInput : ‖compress x-v‖≤3/10^8) :
    ‖u-archivedHeadApply (compress x)‖≤(251/1000:ℝ)*W := by
  let z := compress x
  have h1 := norm_compactHeadApply_sub_le z v
  have h2 := norm_archivedHead_round_le x
  have he : archivedHeadApply z-u =
      (compactHeadApply v-u)+((compactHeadApply z-compactHeadApply v)+
        (archivedHeadApply z-compactHeadApply z)) := by abel
  rw [norm_sub_rev]
  change ‖archivedHeadApply z-u‖≤_
  rw [he]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add hSigned ((norm_add_le _ _).trans (add_le_add h1 h2))).trans ?_
  have hdz' : 30*‖z-v‖≤30*(3/10^8:ℝ) := mul_le_mul_of_nonneg_left hInput (by norm_num)
  have hb' : (5/10^9:ℝ)*‖x‖≤(5/10^9:ℝ)*(14001*W) :=
    mul_le_mul_of_nonneg_left hx (by norm_num)
  linarith

theorem norm_archivedHeadDefect_near
    (s count : ℕ) (text : String)
    (hInput : inputWitnessCheck (groupsInWindow s count) s count text=true)
    (hHead : checkedShard s count text=true)
    (c : ℕ) (hc : c<count) (q : Fin nearColumnCount) (hq : q.val=s+c)
    (hRef : HeadNumeratorReflection q) :
    ‖headDirectionMask q.val - archivedHeadApply (compress (rawHeadColumn q))‖ ≤
      (251/1000:ℝ)*nearWeight q := by
  let D := derivativeCell (readShard s count text) c
  let v : Head := decodeDerivativeInput D
  have hSigned : ‖compactHeadApply v-headDirectionMask q.val‖≤nearWeight q/4 := by
    rw [compactHeadApply]
    exact checkedShard_head_bound s count text hHead c hc q hq
  have hErr : ‖compress (rawHeadColumn q)-v‖≤3/10^8 := by
    change ‖compress (rawHeadColumn q)-decodeDerivativeInput D‖≤_
    exact norm_checkedDerivativeInput_error s count text hInput c hc q hq hRef
  exact norm_archivedHeadDefect_of_compact (rawHeadColumn q) (headDirectionMask q.val) v
    (nearWeight q) (nearWeight_ge_one q) (norm_rawHeadColumn_le q) hSigned hErr

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
