import RadiiPolynomial.Examples.Marchal.Proof.Center.RawRealization
import RadiiPolynomial.Examples.Marchal.Proof.Center.Primitives

/-! Decode the signed dyadic multipliers in the evaluated residual. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.PackedGamma
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Complex (I)

noncomputable section
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def deltaNum (s : ℤ) (j : ℕ) (k n : ℤ) : ℤ×ℤ :=
  let m := (s*k)%3
  if m=0 then (0,0) else
    let z : ℤ := if m=1 then sqrt3Num else -↑sqrt3Num
    let (a,b) := center j k n
    (3*scale*a-z*b,3*scale*b+z*a)

theorem deltaM_coeff (s : ℤ) (j : ℕ) (p : ℤ×ℤ) :
    toRealSeq (deltaM s j).value p =
      if indexed (band j) 20 p then
        ((2:ℂ)^161)⁻¹ * gauss (deltaNum s j p.1 p.2).1 (deltaNum s j p.1 p.2).2 else 0 := by
  have hb : 2*band j<W := by
    have h := band_le j
    change 2*band j < 701
    omega
  change toRealSeq (centeredModel (band j) 20 161 (deltaNum s j) hb).value p = _
  exact centeredModel_coeff _ _ _ _ _ _

private theorem gaussian_mul (x y a b : ℤ) :
    gauss (x*a-y*b) (x*b+y*a) = gauss x y * gauss a b := by
  simp only [gauss,Int.cast_add,Int.cast_sub,Int.cast_mul]
  linear_combination -(y:ℂ)*(b:ℂ)*Complex.I_sq

private theorem phase_numerator (r : ℤ) (a b : ℤ) :
    ((2:ℂ)^161)⁻¹ * gauss
      (3*scale*a-(if r=1 then ↑sqrt3Num else -↑sqrt3Num)*b)
      (3*scale*b+(if r=1 then ↑sqrt3Num else -↑sqrt3Num)*a) =
      ((3:ℂ)/2 +
        (if r=1 then (((roundedSqrt3/2:ℝ):ℂ))*I else -(((roundedSqrt3/2:ℝ):ℂ))*I)) *
      ((scaleNat:ℂ)⁻¹ *gauss a b) := by
  rw [gaussian_mul]
  have he : ((2:ℂ)^161)⁻¹ = (2*(scaleNat:ℂ)^2)⁻¹ := by norm_num [scaleNat]
  rw [he]
  have hs : (scale:ℂ) = (scaleNat:ℂ) := by norm_num [scale,scaleNat]
  have hn : (scaleNat:ℂ) ≠ 0 := by norm_num [scaleNat]
  unfold roundedSqrt3 gauss
  split_ifs <;> push_cast <;> rw [hs] <;> field_simp [hn]

theorem deltaM_value (s : ℤ) (j : ℕ) :
    (deltaM s j).value = roundedDelta s (xM j).value := by
  apply ext_toRealSeq
  funext p
  rw [deltaM_coeff,roundedDelta,toRealSeq_diagCLM,xM_coeff]
  by_cases hb : indexed (band j) 20 p
  · simp only [hb,ite_true]
    by_cases h0 : (s*p.1)%3=0
    · simp [deltaNum,roundedSymbol,h0,gauss]
    · simpa only [deltaNum,roundedSymbol,h0,ite_false] using
        phase_numerator ((s*p.1)%3) (center j p.1 p.2).1 (center j p.1 p.2).2
  · simp [hb]

theorem omegaM_value : omegaM.value = RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega := by
  change realize (centeredModel 0 1 2 (fun _ n => (if n=0 then 2 else -1,0)) (by decide)).data = _
  rw [realize_sum]
  change (∑ j ∈ Finset.range 3, ∑ i ∈ Finset.range 1,
    single (signedIndex 0 1 i j)
      (valueCoeff (centeredModel 0 1 2 (fun _ n => (if n=0 then 2 else -1,0)) (by decide)).data i j)) = _
  unfold RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, valueCoeff,centeredModel,
    Meaning.leaf,RadiiPolynomial.PackedPolynomial.Rectangular.grid_coeff,signedIndex,gauss,
    one_eq_single_zero, show ∀ f, (centered 0 1 4 f).den=4 from fun _ => rfl]
  rw [show (1:Family) = single (0,0) 1 from one_eq_single_zero]
  rw [single_smul (0,-1), single_smul (0,0), single_smul (0,1)]
  module

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
