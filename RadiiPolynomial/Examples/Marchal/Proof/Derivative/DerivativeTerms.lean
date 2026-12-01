import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ResidualWords
import Mathlib.Algebra.BigOperators.Ring.List

/-! Each factor occurrence contributes one signed multiplier in a row
derivative. This is the expansion used by the numerical column generator. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial

noncomputable section
set_option maxRecDepth 4096

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

def separateFactors : List Factor → List (Factor×List Factor)
  | [] => []
  | f::tail => (f,tail)::(separateFactors tail).map (fun (g,l) => (g,f::l))

theorem factorsDerivative_expanded (D : PhaseFamily) (x h : Ambient) (l : List Factor) :
    factorsDerivative D x l h =
      ((separateFactors l).map fun (f,r) => factorLinear D f h*factorsValue D x r).sum := by
  induction l with
  | nil => simp [separateFactors,factorsDerivative]
  | cons f l ih =>
    simp only [factorsDerivative,separateFactors,add_apply,smul_apply,
      smul_eq_mul, List.map_cons,List.map_map,List.sum_cons]
    rw [ih]
    let a := factorValue D f x
    have eqprod (p : Factor×List Factor) :
        factorLinear D p.1 h*factorsValue D x (f::p.2) =
          a*(factorLinear D p.1 h*factorsValue D x p.2) := by
      change _ = factorValue D f x * _
      rw [factorsValue,mul_left_comm]
    have regroup :
        ((separateFactors l).map
          (fun p => factorLinear D p.1 h*factorsValue D x (f::p.2))).sum =
        a*((separateFactors l).map
          (fun p => factorLinear D p.1 h*factorsValue D x p.2)).sum := by
      simp only [eqprod,List.sum_map_mul_left]
    change a*((separateFactors l).map
      (fun p => factorLinear D p.1 h*factorsValue D x p.2)).sum +
        factorsValue D x l * factorLinear D f h =
      factorLinear D f h * factorsValue D x l + ((separateFactors l).map
        (fun p => factorLinear D p.1 h*factorsValue D x (f::p.2))).sum
    rw [regroup]
    ring

structure SignedTerm where
  sign : ℤ
  observation : Observation
  argument : Factor
  otherFactors : List Factor
  deriving DecidableEq, Repr

def wordTerms (w : Word) : List SignedTerm :=
  (separateFactors w.factors).map fun (f,r) => ⟨w.sign,w.observation,f,r⟩

def termAction (D : PhaseFamily) (x h : Ambient) (t : SignedTerm) : Family :=
  (t.sign:ℂ) • observationLinear t.observation
    (factorLinear D t.argument h*factorsValue D x t.otherFactors)

theorem wordDerivative_expanded (D : PhaseFamily) (x h : Ambient) (w : Word) :
    wordDerivative D x w h = ((wordTerms w).map (termAction D x h)).sum := by
  simp only [wordDerivative,smul_apply,ContinuousLinearMap.comp_apply,
    factorsDerivative_expanded,wordTerms,List.map_map]
  let f : (Factor×List Factor) → Family :=
    fun (g,r) => factorLinear D g h * factorsValue D x r
  have aux (l : List (Factor×List Factor)) :
      (w.sign:ℂ) • observationLinear w.observation (l.map f).sum =
        (l.map fun p => (w.sign:ℂ) • observationLinear w.observation (f p)).sum := by
    induction l with
    | nil => simp
    | cons p l ih => simp [List.map_cons,List.sum_cons,map_add,smul_add,←ih]
  exact aux (separateFactors w.factors)

def rowTerms (j : Fin 10) : List SignedTerm :=
  (residualWords j).flatMap wordTerms

theorem lowerWordsDerivative_expanded (D : PhaseFamily) (x h : Ambient) (j : Fin 10) :
    lowerWordsDerivative D x j h = ((rowTerms j).map (termAction D x h)).sum := by
  unfold lowerWordsDerivative rowTerms
  induction residualWords j with
  | nil => simp
  | cons w tail ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,
      add_apply,wordDerivative_expanded,ih]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
