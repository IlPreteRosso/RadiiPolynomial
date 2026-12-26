import RadiiPolynomial.Examples.Marchal.Proof.Geometry.DividedModes
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FamilyRealization
import Mathlib.Analysis.Calculus.SmoothSeries
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open RadiiPolynomial.Examples.Marchal.Internal.Validation RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier RadiiPolynomial.Examples.Marchal
open Polynomial Polynomial.Chebyshev Metric
noncomputable section
local instance : Fact (1≤(sourceWeight:ℝ)) := ⟨by change (1:ℝ)≤11/10;norm_num⟩

theorem mode_odd_part (k : ℤ) (t : ℝ) :
    (Real.cos t:ℂ)*dividedAtom (Real.sin t) k=(phase t k-phase (Real.pi-t) k)/2 := by
  let r:=Real.pi/2-t
  have hU: (U ℝ (k-1)).eval (Real.sin t)*Real.cos t=Real.sin ((k:ℝ)*r) := by
    have h:=U_real_cos r (n:=k-1)
    simpa only [r,Real.cos_pi_div_two_sub,Real.sin_pi_div_two_sub,Int.cast_sub,Int.cast_one,sub_add_cancel] using h
  have hz : (((U ℝ (k-1)).eval (Real.sin t):ℝ):ℂ)*(Real.cos t:ℂ)=Real.sin ((k:ℝ)*r) := by exact_mod_cast hU
  have ht : t=Real.pi/2-r := by dsimp [r];ring
  have hpt : Real.pi-t=Real.pi/2+r := by dsimp [r];ring
  calc
    _ = quarter k * (Real.sin ((k:ℝ)*r):ℂ) := by rw [←hz,dividedAtom];ring
    _ = (phase (Real.pi/2-r) k-phase (Real.pi/2+r) k)/2 := by
      rw [show Real.pi/2-r=Real.pi/2+(-r) by ring,phase_additive_time,phase_additive_time,Complex.ofReal_sin]
      simp only [quarter,Complex.sin,phase,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_neg]
      rw [show (k:ℂ)* -(r:ℂ)*Complex.I = -((k:ℂ)*r*Complex.I) by ring]
      field_simp;ring_nf;simp [Complex.I_sq,sub_eq_add_neg]
    _ = _ := by rw [←ht,←hpt]

theorem eval_time_atom (t:ℝ) (k:ℤ) : scalarTimeEval t (single k 1)=phase t k := by
  rw [scalarTimeEval,liftAlgHom_single]

theorem divided_read (f:FourierL1 sourceWeight) (t:ℝ) :
    (Real.cos t:ℂ)*divided (Real.sin t) (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩) f=
    (scalarTimeEval t f-scalarTimeEval (Real.pi-t) f)/2 := by
  let E:=fun s:ℝ => (scalarTimeEval s).toContinuousLinearMap
  let D:=divided (Real.sin t) (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)
  have h : (Real.cos t:ℂ) • D = (2:ℂ)⁻¹ • (E t - E (Real.pi-t)) := by
    apply continuousLinearMap_ext; intro k
    change (Real.cos t:ℂ)*divided (Real.sin t) _ (single k 1)=
      (2:ℂ)⁻¹*(scalarTimeEval t (single k 1)-scalarTimeEval (Real.pi-t) (single k 1))
    rw [divided,liftCLM_single,one_smul,eval_time_atom,eval_time_atom,←div_eq_inv_mul]
    exact mode_odd_part k t
  change (Real.cos t:ℂ)*D f=(E t f-E (Real.pi-t) f)/2
  rw [div_eq_inv_mul]
  exact DFunLike.congr_fun h f

def dividedValue (f:FourierL1 sourceWeight) (s:ℝ) : ℂ := ∑' k,toRealSeq f k*dividedAtom s k

theorem dividedValue_read (f:FourierL1 sourceWeight) (s:ℝ) (hs:|s|≤1) :
    dividedValue f s=divided s hs f := rfl

theorem dividedValue_hasDerivAt (f:FourierL1 sourceWeight) (s:ℝ) (hs:s∈Set.Ioo (-1:ℝ) 1) :
    HasDerivAt (dividedValue f) (dividedSlope s (abs_le.mpr ⟨hs.1.le,hs.2.le⟩) f) s := by
  let t:=Set.Ioo (-1:ℝ) 1
  have deriv (k:ℤ) (z:ℝ) : HasDerivAt (fun z:ℝ => toRealSeq f k*dividedAtom z k)
      (toRealSeq f k*slopeAtom z k) z := by
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z ((U ℝ (k-1)).hasDerivAt z) |>.const_mul (quarter k)).const_mul _
  have budget (k:ℤ) (z:ℝ) (hz:z∈t) : ‖toRealSeq f k*slopeAtom z k‖ ≤ 10000*‖f k‖ := by
    rw [norm_mul,norm_eq_abs_toReal_mul_weight (𝕜:=ℂ) f k]
    calc
      _ ≤ ‖toRealSeq f k‖*(10000*FiberTrivialization.weight (E:=geomFiberZ ℂ sourceWeight) k) :=
        mul_le_mul_of_nonneg_left (slope_budget z (abs_le.mpr ⟨hz.1.le,hz.2.le⟩) k) (norm_nonneg _)
      _ = _ := by ring
  have base : Summable (fun k => toRealSeq f k * dividedAtom 0 k) :=
    liftCLM_summable (dividedAtom 0) (divided_budget 0 (by norm_num)) f
  exact hasDerivAt_tsum_of_isPreconnected (g':=fun k z => toRealSeq f k*slopeAtom z k) (y:=s)
    ((summable_norm f).mul_left 10000) isOpen_Ioo
    (convex_Ioo (-1:ℝ) 1).isPreconnected (fun k z _ => deriv k z) budget
    (by change (-1:ℝ)<0 ∧ (0:ℝ)<1;norm_num) base hs

end
end RadiiPolynomial.Examples.Marchal.Internal.Geometry
