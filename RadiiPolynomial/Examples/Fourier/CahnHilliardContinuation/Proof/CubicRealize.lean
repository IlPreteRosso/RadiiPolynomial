import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.CenteredData
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.FrequencyRounding

/-! Algebraic realization of the exact snapped cubic numerator. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open Box RadiiPolynomial RadiiPolynomial.lpOneAlg

private abbrev O : Grid := (20,24,24)
private abbrev V : Grid := (60,72,72)
private abbrev S : ℂ := (scale : ℂ)

private theorem realizedScalar_mul (o : Grid) (z : ℤ) (a : Poly3) :
    realizedShift o (AddMonoidAlgebra.single 0 z * a) = (z:ℂ) • realizedShift o a := by
  have h : realizedShift 0 (AddMonoidAlgebra.single (0 : Index) z) = (z:ℂ) • (1 : Family) := by
    rw [realizedShift_single, one_eq_single_zero]
    have hc : natGrid 0-0 = (0:Grid) := rfl
    rw [hc, single_smul]
  calc
    _ = realizedShift (0+o) (AddMonoidAlgebra.single 0 z * a) := by rw [zero_add]
    _ = _ := by rw [realizedShift_mul, h, smul_mul_assoc, one_mul]

private theorem realizedShift_mono :
    realizedShift (40,48,48) (AddMonoidAlgebra.single ((40,48,48) : Index) 1) = 1 := by
  rw [realizedShift_single, one_eq_single_zero, Int.cast_one]
  rfl

private theorem realizedCubed :
    realizedShift V (rawCenter3*rawCenter3*rawCenter3) = (S • snapApproximation)^3 := by
  have h : V = O+O+O := rfl
  rw [h, realizedShift_mul, realizedShift_mul]
  rw [rawCenter_realizes]
  ring

private theorem cTerms :
    realizedShift V
      (AddMonoidAlgebra.single ((60,72,71) : Index) (-(scale^3)) +
       AddMonoidAlgebra.single ((60,72,73) : Index) (-(scale^3))) =
    (-(20:ℂ)*S^3) • chartC := by
  rw [realizedShift_add, realizedShift_single, realizedShift_single]
  have h₁ : natGrid (60,72,71)-V = ((0,0,-1):Grid) := rfl
  have h₂ : natGrid (60,72,73)-V = ((0,0,1):Grid) := rfl
  rw [h₁,h₂]
  simp only [Int.cast_neg, Int.cast_pow]
  rw [single_smul (0,0,-1) (-(S^3)), single_smul (0,0,1) (-(S^3))]
  simp only [chartC, gen₂, smul_smul]
  rw [smul_add, add_comm]
  congr 2 <;> ring

theorem realized_rawCubic :
    realizedShift V rawCubic3 = ((20:ℂ) * S^3) •
      (snapApproximation-snapApproximation^3-chartC) := by
  have h :
      rawCubic3 =
        (AddMonoidAlgebra.single (0 : Index) (20*scale^2) * rawCenter3) *
          AddMonoidAlgebra.single ((40,48,48) : Index) 1 +
        (AddMonoidAlgebra.single (0 : Index) (-20) * (rawCenter3*rawCenter3*rawCenter3) +
          (AddMonoidAlgebra.single ((60,72,71) : Index) (-(scale^3)) +
           AddMonoidAlgebra.single ((60,72,73) : Index) (-(scale^3)))) := rfl
  rw [h, realizedShift_add, realizedShift_add, cTerms, realizedScalar_mul, realizedCubed]
  have h3 : V = O + ((40,48,48):Grid) := rfl
  have h4 :
      realizedShift V ((AddMonoidAlgebra.single (0 : Index) (20*scale^2) * rawCenter3) *
        AddMonoidAlgebra.single ((40,48,48) : Index) 1) =
      ((20:ℂ)*S^2) • (S • snapApproximation) := by
    rw [h3, realizedShift_mul, realizedShift_mono, mul_one, realizedScalar_mul, rawCenter_realizes]
    push_cast
    rfl
  rw [h4]
  simp only [Int.cast_neg, Int.cast_ofNat, Algebra.smul_def, map_mul, map_pow, map_neg]
  ring

theorem raw_realization_of_arrays
    (hLap : realizedShift (60,74,74) rawLap3 =
      (rawDenom : ℂ) • boundedLaplacian piSquareQ snapApproximation)
    (hBeta : realizedShift (0,2,2) rawBeta3 = (32:ℂ) • chartBeta) :
    allRawWitness = boundedLaplacian piSquareQ snapApproximation + cubicPart snapApproximation := by
  have hraw : rawEquation3 = rawLap3 + rawBeta3*rawCubic3 := rfl
  have he := congrArg (realizedShift (60,74,74)) raw_box_identity
  rw [hraw, realizedShift_add, hLap, rawTable_realizes] at he
  have hoff : (60,74,74) = ((0,2,2):Grid)+V := rfl
  have hm : realizedShift (60,74,74) (rawBeta3*rawCubic3) =
      (rawDenom:ℂ) • cubicPart snapApproximation := by
    rw [hoff, realizedShift_mul, hBeta, realized_rawCubic, cubicPart]
    simp only [rawDenom, Algebra.smul_def, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, map_mul, map_pow, map_ofNat]
    ring
  rw [hm, ← smul_add] at he
  have hd : (rawDenom : ℂ) ≠ 0 := by norm_num [rawDenom, scale]
  have hq := congrArg (fun f : Family => (rawDenom : ℂ)⁻¹ • f) he
  simpa only [smul_smul, inv_mul_cancel₀ hd, one_smul] using hq.symm

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
