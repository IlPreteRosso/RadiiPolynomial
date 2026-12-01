import RadiiPolynomial.Examples.Marchal.Proof.Center.LiteralRows
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Product-rule specification for differentiation of the ten raw rows.
The word operands retain the exact source projections and phase operators. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial
open scoped Matrix BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

inductive Factor
  | state (j : Fin 10)
  | delay (s : ℤ) (j : Fin 10)
  | reflected (j : Fin 10)
  | frequency
  deriving DecidableEq, Repr

inductive Observation
  | identity
  | atZero
  | average
  deriving DecidableEq, Repr

structure Word where
  sign : ℤ
  observation : Observation
  factors : List Factor
  deriving DecidableEq, Repr

abbrev PhaseFamily := ℤ → Family →L[ℂ] Family
abbrev RowOperator := Ambient →L[ℂ] Family

def rowProject (j : Fin 10) : RowOperator :=
  PiLp.proj (𝕜 := ℂ) 1 (fun _ : Fin 10 => Family) j

def factorLinear (D : PhaseFamily) : Factor → RowOperator
  | .state j => rowProject j
  | .delay s j => (D s).comp (rowProject j)
  | .reflected j => timeReflect.toContinuousLinearMap.comp (rowProject j)
  | .frequency => 0

def factorConstant : Factor → Family
  | .frequency => RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega
  | _ => 0

def factorValue (D : PhaseFamily) (f : Factor) (x : Ambient) : Family :=
  factorLinear D f x+factorConstant f

theorem factor_hasFDerivAt (D : PhaseFamily) (f : Factor) (x : Ambient) :
    HasFDerivAt (factorValue D f) (factorLinear D f) x :=
  (factorLinear D f).hasFDerivAt.add_const (factorConstant f)

def observationLinear : Observation → (Family →L[ℂ] Family)
  | .identity => ContinuousLinearMap.id ℂ Family
  | .atZero => (lpOneAlg.embSnd timeWeight parameterWeight).toContinuousLinearMap.comp
      timeZero.toContinuousLinearMap
  | .average => timeMean

def factorsValue (D : PhaseFamily) (x : Ambient) : List Factor → Family
  | [] => 1
  | f::tail => factorValue D f x * factorsValue D x tail

def factorsDerivative (D : PhaseFamily) (x : Ambient) : List Factor → RowOperator
  | [] => 0
  | f::tail => factorValue D f x • factorsDerivative D x tail +
      factorsValue D x tail • factorLinear D f

theorem factors_hasFDerivAt (D : PhaseFamily) (x : Ambient) (p : List Factor) :
    HasFDerivAt (fun y => factorsValue D y p) (factorsDerivative D x p) x := by
  induction p with
  | nil => exact hasFDerivAt_const _ _
  | cons f tail ih =>
    exact (factor_hasFDerivAt D f x).mul ih

def wordValue (D : PhaseFamily) (x : Ambient) (w : Word) : Family :=
  (w.sign:ℂ) • observationLinear w.observation (factorsValue D x w.factors)

def wordDerivative (D : PhaseFamily) (x : Ambient) (w : Word) : RowOperator :=
  (w.sign:ℂ) • (observationLinear w.observation).comp (factorsDerivative D x w.factors)

theorem word_hasFDerivAt (D : PhaseFamily) (x : Ambient) (w : Word) :
    HasFDerivAt (fun y => wordValue D y w) (wordDerivative D x w) x := by
  change HasFDerivAt ((w.sign:ℂ) • ((observationLinear w.observation) ∘
    (fun y => factorsValue D y w.factors))) (wordDerivative D x w) x
  exact ((observationLinear w.observation).hasFDerivAt.comp x
    (factors_hasFDerivAt D x w.factors)).const_smul (w.sign:ℂ)

def grammarForce (j : Fin 10) : List Word :=
  [⟨1,.identity,[.state 9,.state 9,.state 9,.delay 1 j]⟩,
   ⟨1,.identity,[.reflected 9,.reflected 9,.reflected 9,.delay 2 j]⟩]

def gammaWords : List Word :=
  [⟨1,.atZero,[.state 9,.state 9,.delay 1 3,.delay 1 3]⟩,
   ⟨1,.atZero,[.state 9,.state 9,.delay 1 4,.delay 1 4]⟩,
   ⟨1,.atZero,[.state 9,.state 9,.state 0,.delay 1 5,.delay 1 5]⟩]

def distanceWords : List Word :=
  [⟨1,.identity,[.state 2]⟩,
   ⟨1,.identity,[.state 9,.state 9,.state 9,.delay 1 3,.delay 1 6]⟩,
   ⟨1,.identity,[.state 9,.state 9,.state 9,.delay 1 4,.delay 1 7]⟩,
   ⟨1,.identity,[.state 9,.state 9,.state 9,.state 0,.delay 1 5,.delay 1 8]⟩]

def residualWords : Fin 10 → List Word :=
  ![[⟨1,.atZero,[.state 5]⟩],
    [⟨1,.average,[.state 3]⟩],
    gammaWords,
    [⟨1,.identity,[.state 1]⟩,⟨-1,.identity,[.frequency,.frequency,.state 3]⟩,
      ⟨2,.identity,[.frequency,.state 7]⟩] ++ grammarForce 3,
    [⟨-1,.identity,[.frequency,.frequency,.state 4]⟩,
      ⟨-2,.identity,[.frequency,.state 6]⟩] ++ grammarForce 4,
    grammarForce 5,
    [⟨-1,.identity,[.state 6]⟩],
    [⟨-1,.identity,[.state 7]⟩],
    [⟨-1,.identity,[.state 8]⟩],
    distanceWords]

def rowConstant (i : Fin 10) : Family :=
  if i=0 ∨ i=2 then 1 else 0

def lowerWords (D : PhaseFamily) (x : Ambient) (i : Fin 10) : Family :=
  ((residualWords i).map (wordValue D x)).sum - rowConstant i

def lowerWordsDerivative (D : PhaseFamily) (x : Ambient) (i : Fin 10) : RowOperator :=
  ((residualWords i).map (wordDerivative D x)).sum

theorem lowerWords_hasFDerivAt (D : PhaseFamily) (x : Ambient) (i : Fin 10) :
    HasFDerivAt (fun y => lowerWords D y i) (lowerWordsDerivative D x i) x := by
  unfold lowerWords
  apply HasFDerivAt.sub_const
  unfold lowerWordsDerivative
  induction residualWords i with
  | nil => exact hasFDerivAt_const _ _
  | cons w rest ih =>
    simp only [List.map_cons,List.sum_cons]
    change HasFDerivAt ((fun y => wordValue D y w) + (fun y => (rest.map (wordValue D y)).sum)) _ x
    exact (word_hasFDerivAt D x w).add ih

theorem exactLowerWords (x : Ambient) (i : Fin 10) :
    lowerWords exactDelta x i = lowerOrder (fun j => x j) i := by
  have hTwo : algebraMap ℂ Family (2:ℂ) = (2:Family) := map_ofNat _ _
  fin_cases i <;>
    simp [lowerWords,lowerOrder,residualWords,grammarForce,gammaWords,distanceWords,rowConstant,
      wordValue,factorsValue,factorValue,factorLinear,factorConstant,rowProject,
      observationLinear,atTimeZero,exactDelta_eq_delta,Fin.isValue,
      Algebra.smul_def,hTwo]
    <;> ring

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
