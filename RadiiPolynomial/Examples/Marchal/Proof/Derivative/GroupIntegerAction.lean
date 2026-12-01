import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupColumn

/-! Reconcile the literal rounded delay symbols and Gaussian products
with the signed integer numerator calculation. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center
open Complex (I)

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 700000
set_option exponentiation.threshold 1024

def gaussianValue (a : ℤ×ℤ) : ℂ := gauss a.1 a.2

theorem gaussianValue_add (a b : ℤ×ℤ) :
    gaussianValue (packedPlus a b)=gaussianValue a+gaussianValue b := by
  simp only [gaussianValue,packedPlus,gauss,Int.cast_add]
  ring

theorem gaussianValue_mul (a b : ℤ×ℤ) :
    gaussianValue (packedMul a b)=gaussianValue a*gaussianValue b := by
  simp only [gaussianValue,packedMul,gauss,Int.cast_add,Int.cast_sub,Int.cast_mul]
  linear_combination -(a.2:ℂ)*(b.2:ℂ)*Complex.I_sq

theorem gaussianValue_scale (z : ℤ) (a : ℤ×ℤ) :
    gaussianValue (z*a.1,z*a.2)=(z:ℂ)*gaussianValue a := by
  simp only [gaussianValue,gauss,Int.cast_mul]
  ring

theorem phaseNumerator_value (s k : ℤ) :
    roundedSymbol s k =
      ((phaseNumerator s k).2:ℂ)⁻¹*gaussianValue (phaseNumerator s k).1 := by
  unfold phaseNumerator roundedSymbol
  dsimp only
  by_cases h : (s*k)%3=0
  · simp [h,gaussianValue,gauss]
  · have hs : (scaleNat:ℂ)≠0 := by norm_num [scaleNat]
    simp only [h,ite_false,gaussianValue,gauss]
    unfold roundedSqrt3
    by_cases h1 : (s*k)%3=1
    · simp only [h1,ite_true,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat]
      push_cast
      field_simp [hs]
    · simp only [h1,ite_false,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Int.cast_neg,
        Nat.cast_mul,Nat.cast_ofNat]
      push_cast
      field_simp [hs]

def factorNumerator (f : Factor) (k : ℤ) : (ℤ×ℤ)×ℕ :=
  match f with | .delay s _ => phaseNumerator s k | _ => ((1,0),1)

theorem factorNumerator_value (f : Factor) (k : ℤ) :
    phaseAction f k =
      ((factorNumerator f k).2:ℂ)⁻¹*gaussianValue (factorNumerator f k).1 := by
  cases f with
  | delay s j => exact phaseNumerator_value s k
  | state j => simp [factorNumerator,phaseAction,gaussianValue,gauss]
  | reflected j => simp [factorNumerator,phaseAction,gaussianValue,gauss]
  | frequency => simp [factorNumerator,phaseAction,gaussianValue,gauss]

theorem contribution_value (g : MultiplierTable) (coeff : Array (ℤ×ℤ)) (k l n : ℤ)
    (a : ℤ×ℤ) (hden : (factorNumerator g.factor k).2*g.den ∣ derivativeDenom)
    (hp : 0<(factorNumerator g.factor k).2) (hg : 0<g.den) :
    (derivativeDenom:ℂ)⁻¹*gaussianValue (groupContribution g coeff k l n a) =
      (g.den:ℂ)⁻¹*gaussianValue (selectedCoeff g coeff (modeAction g.factor k) l n) *
        (phaseAction g.factor k*gaussianValue a) := by
  let s := factorNumerator g.factor k
  let w := selectedCoeff g coeff (modeAction g.factor k) l n
  let q := derivativeDenom/(s.2*g.den)
  change (derivativeDenom:ℂ)⁻¹ *
      gaussianValue ((q:ℤ)*(packedMul (packedMul a s.1) w).1,
        (q:ℤ)*(packedMul (packedMul a s.1) w).2) = _
  rw [gaussianValue_scale,gaussianValue_mul,gaussianValue_mul,factorNumerator_value]
  have h := Nat.div_mul_cancel hden
  change q*(s.2*g.den)=derivativeDenom at h
  have he : (q:ℂ)*((s.2:ℂ)*(g.den:ℂ))=(derivativeDenom:ℂ) := by exact_mod_cast h
  have hq : (q:ℂ)≠0 := by
    intro hn
    rw [hn,zero_mul] at he
    norm_num [derivativeDenom,scaleNat] at he
  have ha : (s.2:ℂ)≠0 := by exact_mod_cast hp.ne'
  have hb : (g.den:ℂ)≠0 := by exact_mod_cast hg.ne'
  simp only [Int.cast_natCast]
  change (derivativeDenom:ℂ)⁻¹*((q:ℂ)*(gaussianValue a*gaussianValue s.1*gaussianValue w)) =
    (g.den:ℂ)⁻¹*gaussianValue w*((s.2:ℂ)⁻¹*gaussianValue s.1*gaussianValue a)
  rw [←he]
  field_simp [ha,hb,hq]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
