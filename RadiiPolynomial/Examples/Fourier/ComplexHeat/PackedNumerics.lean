import RadiiPolynomial.Examples.Fourier.ComplexHeat.DefectPerturbation
import RadiiPolynomial.Certification.Arithmetic.PackedPolynomial

/-!
The independent time-step check uses exact signed integer convolution. The spatial
offset is 25 for each input and 50 for their product. The time stride of 101
contains the full spatial product, so it cannot wrap into a different power of time.
-/

noncomputable section
open scoped Polynomial
open Polynomial RadiiPolynomial.PackedPolynomial

namespace RadiiPolynomial.Examples.Fourier.ComplexHeat

/-- A common denominator for every dyadic in the tape. -/
def commonDyadic : ℤ := 2^252

def scaled (x : ℚ) : ℤ := (x * commonDyadic).num

def scaledComponent (i j k : ℕ) (imag : Bool) : ℤ :=
  let z := reconstructedPair i j ((k : ℤ)-25)
  scaled (if imag then z.2 else z.1)

def inputTable (i : ℕ) (imag : Bool) : Array ℤ :=
  Array.ofFn (fun n : Fin (21*101) =>
    if n.val % 101 < 51 then scaledComponent i (n.val / 101) (n.val % 101) imag else 0)

def inputExpression (i : ℕ) (imag : Bool) : Expr := table (inputTable i imag) 0 12

def subExpression (p q : Expr) : Expr := .add p (.mul (.const (-1)) q)

theorem subExpression_poly (p q : Expr) :
    (subExpression p q).poly = p.poly - q.poly := by
  simp [subExpression, Expr.poly, sub_eq_add_neg]

def quadraticExpression (i : ℕ) (imag : Bool) : Expr :=
  let u := inputExpression i false
  let v := inputExpression i true
  if imag then .mul (.const 2) (.mul u v)
  else subExpression (.mul u u) (.mul v v)

def packBits : ℕ := 568

/-- Balanced signed block extraction. The coefficient bounds and exact packed
equality are checked independently of how this proposal is extracted. -/
def signedDigits : ℕ → ℤ → Array ℤ
  | 0, z => #[z]
  | depth+1, z =>
    let places := 2^depth * packBits
    let high := z >>> places
    let low := z - (high <<< places)
    let carry := ((1:ℤ) <<< (places - 1)) ≤ low
    let lower := if carry then low - ((1:ℤ) <<< places) else low
    let upper := if carry then high + 1 else high
    signedDigits depth lower ++ signedDigits depth upper

def outputTable (i : ℕ) (imag : Bool) : Array ℤ :=
  signedDigits 13 ((quadraticExpression i imag).packed packBits)

def outputExpression (i : ℕ) (imag : Bool) : Expr := table (outputTable i imag) 0 13

def outputCell (data : Array ℤ) (j : ℕ) (k : ℤ) : ℤ :=
  data[101*j + (k+50).toNat]?.getD 0

def rawResidualPair (i j : ℕ) (k : ℤ) (r im : Array ℤ) : ℚ × ℚ :=
  let p := reconstructedPair i j k
  let q := reconstructedPair i (j+1) k
  let lap := laplaceHatQ k
  let c := phaseHatQ i
  let x := lap*p.1 + (outputCell r j k : ℚ)/(commonDyadic : ℚ)^2
  let y := lap*p.2 + (outputCell im j k : ℚ)/(commonDyadic : ℚ)^2
  (((j+1 : ℕ) : ℚ)*q.1 - c.1*x + c.2*y, ((j+1 : ℕ) : ℚ)*q.2 - c.2*x - c.1*y)

def rawResidualMajorant (i : ℕ) (r im : Array ℤ) : ℚ :=
  ∑ k ∈ residualModes, ∑ j ∈ Finset.range 41,
    (|(rawResidualPair i j k r im).1| + |(rawResidualPair i j k r im).2|)

def packedScalarCheck (i : ℕ) : Prop :=
  let r := outputTable i false
  let im := outputTable i true
  rawResidualMajorant i r im + defectAllowance ≤ (replayRow i).defect

def packedPolynomialCheck (i : ℕ) (imag : Bool) : Prop :=
  let expr := subExpression (quadraticExpression i imag) (outputExpression i imag)
  expr.sizeBound < (2:ℤ)^packBits ∧ expr.packed packBits = 0

instance (i : ℕ) : Decidable (packedScalarCheck i) := by
  unfold packedScalarCheck
  dsimp only
  infer_instance

instance (i : ℕ) (imag : Bool) : Decidable (packedPolynomialCheck i imag) := by
  unfold packedPolynomialCheck
  dsimp only
  infer_instance

theorem packedScalar_checks : ∀ i : Fin 256, packedScalarCheck i.val := by
  native_decide

theorem packedPolynomial_checks : ∀ (i : Fin 256) (imag : Bool),
    packedPolynomialCheck i.val imag := by
  native_decide

theorem scaled_components_exact :
    ∀ (i : Fin 256) (j : Fin 21) (k : Fin 51),
      (scaledComponent i.val j.val k.val false : ℚ) / (commonDyadic : ℚ) =
        (reconstructedPair i.val j.val ((k.val : ℤ)-25)).1 ∧
      (scaledComponent i.val j.val k.val true : ℚ) / (commonDyadic : ℚ) =
        (reconstructedPair i.val j.val ((k.val : ℤ)-25)).2 := by
    native_decide

end RadiiPolynomial.Examples.Fourier.ComplexHeat
