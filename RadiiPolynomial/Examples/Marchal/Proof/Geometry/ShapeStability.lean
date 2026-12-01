import RadiiPolynomial.Examples.Marchal.Proof.Geometry.ShapeError
import RadiiPolynomial.Examples.Marchal.Proof.Geometry.CenterArea
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FibreRestriction
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open RadiiPolynomial.Examples.Marchal.Internal.Validation RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier RadiiPolynomial.Examples.Marchal
open Polynomial Polynomial.Chebyshev Metric
noncomputable section
local instance : Fact (1≤(sourceWeight:ℝ)) := ⟨by change (1:ℝ)≤11/10;norm_num⟩

theorem divided_area_negative (x:ClosedState) (hX:‖x-regeneratedCenter‖≤1/19500000)
    (s:ℝ) (hs:|s|≤1) :
    dividedRe (timeLane x 4) s*slopeRe (timeLane x 5) s hs-
      dividedRe (timeLane x 5) s*slopeRe (timeLane x 4) s hs ≤ -(19/100:ℝ) := by
  let y:=fun (v:ClosedState) (i:Fin 10) => dividedRe (timeLane v i) s
  let z:=fun (v:ClosedState) (i:Fin 10) => slopeRe (timeLane v i) s hs
  let c:=regeneratedCenter
  have e (i j:Fin 10) (hi:i=4 ∨ i=5) (hj:j=4 ∨ j=5) : |y x i*z x j-y c i*z c j|≤1/500 := by
    have h:=product_error (y c i) (z c j) (y x i-y c i) (z x j-z c j) (nominal_norms s hs i hi).1
      (nominal_norms s hs j hj).2 (observed_error x hX i s hs).1 (observed_error x hX j s hs).2
    rw [show y c i+(y x i-y c i)=y x i by ring,show z c j+(z x j-z c j)=z x j by ring] at h
    exact h
  have h:=nominal_area_bound s hs
  change y c 4*z c 5-y c 5*z c 4≤_ at h
  change y x 4*z x 5-y x 5*z x 4≤_
  linarith only [h,(abs_le.mp (e 4 5 (Or.inl rfl) (Or.inr rfl))).2,(abs_le.mp (e 5 4 (Or.inr rfl) (Or.inl rfl))).1]

theorem angular_rate_first_lobe (x:ClosedState) (hX:‖x-regeneratedCenter‖≤1/19500000)
    (hRaw:∀ j p,rawResidual (fun i=>x.val i) j p=0) (t:ℝ) (ht:t∈Set.Ioo (-(Real.pi/2)) (Real.pi/2)) :
    readU x 0 1 t*readV x 0 2 t-readU x 0 2 t*readV x 0 1 t<0 := by
  have hc:0<Real.cos t:=Real.cos_pos_of_mem_Ioo ht
  have hs:Real.sin t∈Set.Ioo (-1:ℝ) 1 := by
    have e:=Real.sin_sq_add_cos_sq t
    constructor <;> nlinarith [Real.sin_le_one t,Real.neg_one_le_sin t,sq_pos_of_pos hc]
  rw [angular_divided_identity x hRaw t hs]
  apply mul_neg_of_pos_of_neg (pow_pos hc 3)
  exact (divided_area_negative x hX _ _).trans_lt (by norm_num)

end
end RadiiPolynomial.Examples.Marchal.Internal.Geometry
