import RadiiPolynomial.Examples.Marchal.Proof.Geometry.CenterReadback
import RadiiPolynomial.Examples.Marchal.Proof.Geometry.ShapePolynomial
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open RadiiPolynomial.Examples.Marchal.Internal.Validation RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier RadiiPolynomial.Examples.Marchal
open Polynomial Polynomial.Chebyshev
noncomputable section
local instance : Fact (1≤(sourceWeight:ℝ)) := ⟨by change (1:ℝ)≤11/10;norm_num⟩

private theorem scaled_upper (v₁ v₂ d₁ d₂ S:ℝ) (hS:0<S) (h:v₁*d₂-v₂*d₁ ≤ -(S^2)/5) :
    v₁/S*(d₂/S)-v₂/S*(d₁/S)≤ -1/5 := by
  rw [show v₁/S*(d₂/S)-v₂/S*(d₁/S)=(v₁*d₂-v₂*d₁)/(S^2) by ring]
  apply (div_le_iff₀ (sq_pos_of_pos hS)).mpr
  linarith only [h]

theorem nominal_area_bound (s:ℝ) (hs:|s|≤1) :
    dividedRe (timeLane regeneratedCenter 4) s*slopeRe (timeLane regeneratedCenter 5) s hs-
    dividedRe (timeLane regeneratedCenter 5) s*slopeRe (timeLane regeneratedCenter 4) s hs≤ -1/5 := by
  obtain ⟨hy,hy'⟩:=center_values s hs 4 (Or.inl rfl)
  obtain ⟨hz,hz'⟩:=center_values s hs 5 (Or.inr rfl)
  rw [hy,hy',hz,hz']
  have h:=center_area_upper s hs
  change (centerPoly sineY).eval s/(scaleNat:ℝ)*((centerPoly sineZ).derivative.eval s/(scaleNat:ℝ))-
    (centerPoly sineZ).eval s/(scaleNat:ℝ)*((centerPoly sineY).derivative.eval s/(scaleNat:ℝ))≤_
  have hS:0<(scaleNat:ℝ):=by norm_num [scaleNat]
  exact scaled_upper _ _ _ _ _ hS h

end
end RadiiPolynomial.Examples.Marchal.Internal.Geometry
