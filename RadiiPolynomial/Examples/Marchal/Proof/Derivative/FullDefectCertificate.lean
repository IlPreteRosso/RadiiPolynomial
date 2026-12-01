import RadiiPolynomial.Examples.Marchal.Proof.Derivative.NearColumnBound
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.RoundedDefectAssembly
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadInputFirst
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock0
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock32
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock32
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock64
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock64
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock96
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock96
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock128
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock128
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock160
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock160
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock192
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock192
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock224
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock224
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock256
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock256
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock288
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock288
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock320
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock320
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock352
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock352
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock384
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock384
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock416
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock416
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock432
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock432
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock448
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock448
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock464
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock464
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock480
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock480
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock496
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock496
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock512
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock512
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock528
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock528
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock544
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock544
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionBlock560
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InputBlock560

/-! The signed finite blocks cover all near directions of the marked
Fourier–Chebyshev state. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial Metric

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

structure VerifiedNearShard where
  start : ℕ
  count : ℕ
  text : String
  inputCheck : inputWitnessCheck (groupsInWindow start count) start count text=true
  headCheck : checkedShard start count text=true
  reflectionCheck : inputReflectionCheck (groupsInWindow start count) start count=true

def verifiedNearShards : Array VerifiedNearShard := #[
  ⟨0,32,firstNearTable,headInput0Readback,firstNear,reflectionBlock0⟩,
  ⟨32,32,inputs32,headInput32Readback,headBlock32,reflectionBlock32⟩,
  ⟨64,32,inputs64,headInput64Readback,headBlock64,reflectionBlock64⟩,
  ⟨96,32,inputs96,headInput96Readback,headBlock96,reflectionBlock96⟩,
  ⟨128,32,inputs128,headInput128Readback,headBlock128,reflectionBlock128⟩,
  ⟨160,32,inputs160,headInput160Readback,headBlock160,reflectionBlock160⟩,
  ⟨192,32,inputs192,headInput192Readback,headBlock192,reflectionBlock192⟩,
  ⟨224,32,inputs224,headInput224Readback,headBlock224,reflectionBlock224⟩,
  ⟨256,32,inputs256,headInput256Readback,headBlock256,reflectionBlock256⟩,
  ⟨288,32,inputs288,headInput288Readback,headBlock288,reflectionBlock288⟩,
  ⟨320,32,inputs320,headInput320Readback,headBlock320,reflectionBlock320⟩,
  ⟨352,32,inputs352,headInput352Readback,headBlock352,reflectionBlock352⟩,
  ⟨384,32,inputs384,headInput384Readback,headBlock384,reflectionBlock384⟩,
  ⟨416,16,inputs416,headInput416Readback,headBlock416,reflectionBlock416⟩,
  ⟨432,16,inputs432,headInput432Readback,headBlock432,reflectionBlock432⟩,
  ⟨448,16,inputs448,headInput448Readback,headBlock448,reflectionBlock448⟩,
  ⟨464,16,inputs464,headInput464Readback,headBlock464,reflectionBlock464⟩,
  ⟨480,16,inputs480,headInput480Readback,headBlock480,reflectionBlock480⟩,
  ⟨496,16,inputs496,headInput496Readback,headBlock496,reflectionBlock496⟩,
  ⟨512,16,inputs512,headInput512Readback,headBlock512,reflectionBlock512⟩,
  ⟨528,16,inputs528,headInput528Readback,headBlock528,reflectionBlock528⟩,
  ⟨544,16,inputs544,headInput544Readback,headBlock544,reflectionBlock544⟩,
  ⟨560,6,inputs560,headInput560Readback,headBlock560,reflectionBlock560⟩
]

def nearShardCovers (q : Fin nearColumnCount) (i : Fin verifiedNearShards.size) : Prop :=
  let s := verifiedNearShards[i.val]
  s.start ≤ q.val ∧ q.val < s.start+s.count

instance (q : Fin nearColumnCount) (i : Fin verifiedNearShards.size) :
    Decidable (nearShardCovers q i) := by
  unfold nearShardCovers
  infer_instance

theorem nearShardCoverage :
    ∀ q : Fin nearColumnCount, ∃ i : Fin verifiedNearShards.size, nearShardCovers q i := by
  native_decide

theorem all_near_defect (q : Fin nearColumnCount) :
    ‖roundedDefect (nearDirection q)‖ ≤ (699/1000:ℝ)*nearWeight q := by
  obtain ⟨i,hi⟩ := nearShardCoverage q
  let s := verifiedNearShards[i.val]
  have hI : s.start ≤ q.val ∧ q.val<s.start+s.count := hi
  exact near_column_defect s.start s.count s.text s.inputCheck s.headCheck s.reflectionCheck
    (q.val-s.start) (by omega) q (by omega)

theorem actual_centre_defect :
    ‖ContinuousLinearMap.id ℂ ClosedState-closedDerivative regeneratedCenter‖ ≤ 7/10 :=
  centreDefect_transfer (norm_roundedDefect_of_near all_near_defect)

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
