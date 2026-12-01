import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData
import Mathlib.Data.Nat.Sqrt

/-! Checked mode magnitudes bound the finite signed multipliers with no
assumption on the phases of the input coefficients. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 550000

def groupValue (g : MultiplierTable) : Family :=
  (groupModel g.target g.observation g.factor).value

def coeffValue (g : MultiplierTable) (p : ℤ×ℤ) : ℂ :=
  let z := lookupCoefficient g g.read p
  (g.den:ℂ)⁻¹ * gauss z.1 z.2

theorem groupValue_synthesis (g : MultiplierTable) (h : geometryCheck g) :
    groupValue g = rectangle g.k g.n (coeffValue g) := by
  apply ext_toRealSeq
  funext p
  rw [rectangle_coeff]
  change toRealSeq (groupModel g.target g.observation g.factor).value p = _
  rw [group_coeff_data g h p]
  by_cases ht : indexed g.k g.n p
  · rw [ite_eq_left ht]
    rfl
  · simp [ht,lookupCoefficient,gauss]

theorem gauss_sq_norm (a b : ℤ) :
    ‖gauss a b‖^2=(a.natAbs:ℝ)^2+(b.natAbs:ℝ)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  have h₁ : (gauss a b).re=(a:ℝ) := by simp [gauss, Complex.mul_re]
  have h₂ : (gauss a b).im=(b:ℝ) := by simp [gauss, Complex.mul_im]
  rw [h₁,h₂,Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs,sq_abs,sq_abs]
  ring

theorem ceilMagnitude_sound (p : ℤ×ℤ) :
    ‖gauss p.1 p.2‖≤(ceilMagnitude p:ℝ) := by
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity),gauss_sq_norm]
  have h : p.1.natAbs^2+p.2.natAbs^2≤ceilMagnitude p^2 := by
    unfold ceilMagnitude
    dsimp only
    split_ifs with he
    · exact he.ge
    · exact (Nat.lt_succ_sqrt' _).le
  exact_mod_cast h

theorem norm_coeffValue_le (g : MultiplierTable) (p : ℤ×ℤ) :
    ‖coeffValue g p‖ ≤ (ceilMagnitude (lookupCoefficient g g.read p):ℝ)/(g.den:ℝ) := by
  unfold coeffValue
  dsimp only
  rw [norm_mul,norm_inv,show ‖(g.den:ℂ)‖ = (g.den:ℝ) by simp,div_eq_mul_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right (ceilMagnitude_sound _) (by positivity)

private theorem fold_cost (l : List ℕ) (f : ℕ → ℕ) (a : ℕ) :
    l.foldl (fun z n => z+f n) a = a+(l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons n l ih => simp [ih,add_assoc]

theorem magnitudeAtMode_eq (g : MultiplierTable) (data : Array (ℤ×ℤ)) (k : ℕ) :
    magnitudeAtMode g data k =
       ∑ n ∈ Finset.range (2*g.n+1), ceilMagnitude data[address k n]! := by
  unfold magnitudeAtMode
  rw [fold_cost,zero_add,←List.sum_toFinset _ List.nodup_range,List.toFinset_range]

theorem readModeBudget_eq (g : MultiplierTable) (h : modeBudgetCheck g=true)
    {k : ℕ} (hk : k<2*g.k+1) :
    magnitudeAtMode g g.read k = (readModeBudget g)[k]! := by
  unfold modeBudgetCheck at h
  exact beq_iff_eq.mp (List.all_eq_true.mp h k (List.mem_range.mpr hk))

theorem groupCoeff_inGrid (g : MultiplierTable) {k n : ℕ}
    (hk : k<2*g.k+1) (hn : n<2*g.n+1) :
    lookupCoefficient g g.read (signedIndex g.k g.n k n) = g.read[address k n]! := by
  let p := signedIndex g.k g.n k n
  have h : indexed g.k g.n p := by unfold indexed; dsimp [p,signedIndex]; omega
  have he : (p.1+g.k).toNat=k ∧ (p.2+g.n).toNat=n := by dsimp [p,signedIndex]; omega
  change lookupCoefficient g g.read p=_
  rw [lookupCoefficient,ite_eq_left h,he.1,he.2]

theorem rowMagnitude_le (g : MultiplierTable) (check : modeBudgetCheck g=true)
    {k : ℕ} (hk : k<2*g.k+1) :
    (∑ n ∈ Finset.range (2*g.n+1), ‖coeffValue g (signedIndex g.k g.n k n)‖) ≤
      ((readModeBudget g)[k]! : ℝ)/(g.den:ℝ) := by
  rw [←readModeBudget_eq g check hk,magnitudeAtMode_eq,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro n hn
  have h := norm_coeffValue_le g (signedIndex g.k g.n k n)
  rwa [groupCoeff_inGrid g hk (Finset.mem_range.mp hn)] at h

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
