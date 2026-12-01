import RadiiPolynomial.Examples.Marchal.Proof.Geometry.CenterObservation
import RadiiPolynomial.Examples.Marchal.Proof.Geometry.PolynomialValues
import RadiiPolynomial.Examples.Marchal.Proof.Geometry.AngularIdentity
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open RadiiPolynomial.Examples.Marchal.Internal.Validation RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier RadiiPolynomial.Examples.Marchal
open Polynomial Polynomial.Chebyshev
noncomputable section
local instance : Fact (1≤(sourceWeight:ℝ)) := ⟨by change (1:ℝ)≤11/10;norm_num⟩

theorem pair_observe (L:FourierL1 sourceWeight →L[ℂ] ℂ) (b:Fin 70→ℝ)
    (hp:∀ i:Fin 70,L (single (posMode i) 1)=quarter (posMode i)*(b i:ℂ))
    (hn:∀ i:Fin 70,L (single (-posMode i) 1)=quarter (-posMode i)* -(b i:ℂ))
    (j:Fin 10) (hj:j=4 ∨ j=5) :
    (L (timeLane regeneratedCenter j)).re=
      (∑ i:Fin 70,(((sineTable j.val)[i.val]!:ℤ):ℝ)*b i)/(scaleNat:ℝ) := by
  change (L (partialEval 0 (regenerated j))).re=_
  rw [←pairCenter_eq _ hj,pairCenter,map_sum,←Complex.reCLM_apply,map_sum,Finset.sum_div]
  apply Finset.sum_congr rfl;intro i _
  rw [Complex.reCLM_apply,map_add,single_smul,map_smul,single_smul (-posMode i),map_smul,hp,hn]
  simp only [smul_eq_mul]
  have h:=pair_factor j hj i
  rw [show coeffAtZero j (posMode i)*(quarter (posMode i)*(b i:ℂ))+
      coeffAtZero j (-posMode i)*(quarter (-posMode i)* -(b i:ℂ))=
      (coeffAtZero j (posMode i)*quarter (posMode i)-coeffAtZero j (-posMode i)*quarter (-posMode i))*(b i:ℂ) by ring,h]
  rw [←Complex.ofReal_intCast,←Complex.ofReal_natCast,←Complex.ofReal_div,←Complex.ofReal_mul,Complex.ofReal_re]
  ring

theorem center_values (s:ℝ) (hs:|s|≤1) (j:Fin 10) (hj:j=4 ∨ j=5) :
    dividedRe (timeLane regeneratedCenter j) s=(centerPoly (sineTable j.val)).eval s/(scaleNat:ℝ) ∧
    slopeRe (timeLane regeneratedCenter j) s hs=(centerPoly (sineTable j.val)).derivative.eval s/(scaleNat:ℝ) := by
  have e (i:Fin 70) : posMode i-1=(i.val:ℤ) := by unfold posMode;ring
  constructor
  · unfold dividedRe
    rw [dividedValue_read _ _ hs]
    apply Eq.trans (pair_observe (divided s hs) (fun i=>(U ℝ i.val).eval s) ?_ ?_ j hj)
    · simp only [centerPoly,eval_finsetSum,eval_mul,eval_C]
    · intro i;simp only [divided,liftCLM_single,one_smul,dividedAtom,e]
    · intro i;simp only [divided,liftCLM_single,one_smul,dividedAtom,U_neg_sub_one,e,eval_neg,Complex.ofReal_neg]
  · unfold slopeRe
    apply Eq.trans (pair_observe (dividedSlope s hs) (fun i=>(U ℝ i.val).derivative.eval s) ?_ ?_ j hj)
    · simp only [centerPoly,derivative_sum,derivative_mul,derivative_C,zero_mul,zero_add,eval_finsetSum,eval_mul,eval_C]
    · intro i;simp only [dividedSlope,liftCLM_single,one_smul,slopeAtom,e]
    · intro i;simp only [dividedSlope,liftCLM_single,one_smul,slopeAtom,U_neg_sub_one,derivative_neg,e,eval_neg,Complex.ofReal_neg]

end
end RadiiPolynomial.Examples.Marchal.Internal.Geometry
