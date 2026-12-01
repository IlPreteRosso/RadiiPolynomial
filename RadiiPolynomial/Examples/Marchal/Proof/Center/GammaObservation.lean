import RadiiPolynomial.Examples.Marchal.Proof.Center.FiniteSynthesis
import RadiiPolynomial.Examples.Marchal.Proof.Family.DelayConstants

/-! The literal time-zero observations of the five regenerated inputs to
the gamma anchor. Mode sums are split into two signed integer axes;
the order-three phase contributes the single algebraic factor sqrt(3). -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.PackedGamma
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open RadiiPolynomial.Examples.Marchal.Internal.DelayConstants
open Complex (I)
open scoped BigOperators

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def sumAt (j : ℕ) (n : ℤ) : ℤ×ℤ :=
  let m := band j
  (∑ k ∈ Finset.range (2*m+1), (center j ((k:ℤ)-m) n).1,
   ∑ k ∈ Finset.range (2*m+1), (center j ((k:ℤ)-m) n).2)

def uShift (k : ℤ) : ℤ := if k%3=0 then 0 else 3
def vShift (k : ℤ) : ℤ := if k%3=0 then 0 else if k%3=1 then 1 else -1

def shiftAt (j : ℕ) (n : ℤ) : (ℤ×ℤ)×(ℤ×ℤ) :=
  let m := band j
  let s := Finset.range (2*m+1)
  let k : ℕ → ℤ := fun i => (i:ℤ)-m
  let a := fun i => (center j (k i) n).1
  let b := fun i => (center j (k i) n).2
  ((∑ i ∈ s, uShift (k i)*a i, ∑ i ∈ s, uShift (k i)*b i),
   (∑ i ∈ s, -(vShift (k i)*b i), ∑ i ∈ s, vShift (k i)*a i))

private theorem phase_axes (k : ℤ) : exactSymbol 1 k =
    ((uShift k:ℂ)+I*(Real.sqrt 3:ℂ)*(vShift k:ℂ))/2 := by
  unfold exactSymbol uShift vShift
  rw [Int.cast_one,one_mul,phase_angle_mod]
  have hk : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
  rcases hk with h|h|h <;> norm_num [h,root₁,root₂] <;> ring

theorem source_timeZero (j : Fin 10) :
    timeZero (regenerated j) =
      paramSynth 20 (fun n => (scaleNat:ℂ)⁻¹ * gauss (sumAt j.val n).1 (sumAt j.val n).2) := by
  rw [regenerated_synthesis,timeZero_rectangle]
  congr 1
  funext n
  unfold nominal sumAt gauss
  push_cast
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]

theorem source_timeZero_delta (j : Fin 10) :
    timeZero (exactDelta 1 (regenerated j)) = paramSynth 20 (fun n =>
      (2*(scaleNat:ℂ))⁻¹ * (gauss (shiftAt j.val n).1.1 (shiftAt j.val n).1.2 +
        (Real.sqrt 3:ℂ)*gauss (shiftAt j.val n).2.1 (shiftAt j.val n).2.2)) := by
  rw [regenerated_synthesis,exactDelta,diag_rectangle,timeZero_rectangle]
  congr 1
  funext n
  simp only [nominal,phase_axes,shiftAt,gauss]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [div_eq_mul_inv,mul_inv_rev]
  linear_combination (Real.sqrt 3:ℂ)*(vShift ((i:ℤ)-band j.val):ℂ) *
    ((center j.val ((i:ℤ)-band j.val) n).2:ℂ)*(scaleNat:ℂ)⁻¹*(2:ℂ)⁻¹*Complex.I_sq

private theorem gammaObservationGrid : ∀ q : Fin 41,
    let n : ℤ := (q.val:ℤ)-20
    sumAt 0 n = (aCoeff n,0) ∧ sumAt 9 n = (wCoeff n,0) ∧
    shiftAt 3 n = ((2*evenShiftCoeff 4 n,0),(0,0)) ∧
    shiftAt 4 n = ((0,0),(2*oddShiftCoeff n,0)) ∧
    shiftAt 5 n = ((2*evenShiftCoeff 286 n,0),(0,0)) := by native_decide

theorem gammaObservationAt {n : ℤ} (h : n.natAbs ≤ 20) :
    sumAt 0 n = (aCoeff n,0) ∧ sumAt 9 n = (wCoeff n,0) ∧
    shiftAt 3 n = ((2*evenShiftCoeff 4 n,0),(0,0)) ∧
    shiftAt 4 n = ((0,0),(2*oddShiftCoeff n,0)) ∧
    shiftAt 5 n = ((2*evenShiftCoeff 286 n,0),(0,0)) := by
  let q : Fin 41 := ⟨(n+20).toNat,by omega⟩
  have hq : (q.val:ℤ)-20=n := by dsimp [q]; omega
  simpa only [hq] using gammaObservationGrid q

end RadiiPolynomial.Examples.Marchal.Internal.Center
