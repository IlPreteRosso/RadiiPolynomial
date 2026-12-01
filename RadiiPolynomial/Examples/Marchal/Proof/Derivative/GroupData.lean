import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupModels

/-! One data record for a signed derivative multiplier and its per-mode
absolute value budget. The coefficient and magnitude checks are separate. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.PackedGamma RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators

structure MultiplierTable where
  target : Fin 10
  observation : Observation
  factor : Factor
  k : ℕ
  n : ℕ
  den : ℕ
  coefficients : Array (ℤ×ℤ)
  modes : String

def MultiplierTable.rect (g : MultiplierTable) : Rect :=
  groupRect g.target g.observation g.factor

def MultiplierTable.read (g : MultiplierTable) : Array (ℤ×ℤ) :=
  g.coefficients

def lookupCoefficient (g : MultiplierTable) (data : Array (ℤ×ℤ))
    (p : ℤ×ℤ) : ℤ×ℤ :=
  if indexed g.k g.n p then data[address (p.1+g.k).toNat (p.2+g.n).toNat]! else (0,0)

def geometryCheck (g : MultiplierTable) : Prop :=
  g.rect.k=g.k ∧ g.rect.n=g.n ∧ g.rect.den=g.den ∧
    2*g.k<W ∧ 0<g.den ∧ groupedCheck g.rect g.coefficients

instance (g : MultiplierTable) : Decidable (geometryCheck g) := by unfold geometryCheck; infer_instance

noncomputable section
set_option maxHeartbeats 400000

theorem group_coeff_data (g : MultiplierTable) (h : geometryCheck g) (p : ℤ×ℤ) :
    let v := lookupCoefficient g g.read p
    toRealSeq (groupModel g.target g.observation g.factor).value p =
      (g.den:ℂ)⁻¹ * gauss v.1 v.2 := by
  rcases h with ⟨hk,hn,hd,hW,_,hcheck⟩
  have hW' : 2*g.rect.k<W := by simpa only [hk] using hW
  have hcheck' := grouped_value_coeff (groupModel g.target g.observation g.factor) hW'
    g.coefficients hcheck p
  have he : signedGroupCoeff g.rect g.coefficients p = lookupCoefficient g g.read p := by
    unfold signedGroupCoeff groupedWitness lookupCoefficient MultiplierTable.read
    simp only [hk,hn]
  change toRealSeq (groupModel g.target g.observation g.factor).value p =
    (g.rect.den:ℂ)⁻¹ * gauss (signedGroupCoeff g.rect g.coefficients p).1
      (signedGroupCoeff g.rect g.coefficients p).2 at hcheck'
  simpa only [hd,he] using hcheck'

end

def ceilMagnitude (z : ℤ×ℤ) : ℕ :=
  let s := z.1.natAbs^2+z.2.natAbs^2
  let a := s.sqrt
  if a^2=s then a else a+1

def readModeBudget (g : MultiplierTable) : Array ℕ :=
  (lines g.modes).foldl (init := Array.replicate (2*g.k+1) 0) fun data line =>
    let cols := (line.splitOn "\t").toArray
    let k : ℤ := cols[0]!.toInt?.getD 0
    data.set! (k+g.k).toNat (readHex cols[1]!)

def magnitudeAtMode (g : MultiplierTable) (data : Array (ℤ×ℤ)) (k : ℕ) : ℕ :=
  (List.range (2*g.n+1)).foldl (fun z n =>
    z+ceilMagnitude data[address k n]!) 0

def modeBudgetCheck (g : MultiplierTable) : Bool :=
  let data := g.read
  let mode := readModeBudget g
  (List.range (2*g.k+1)).all fun k => magnitudeAtMode g data k == mode[k]!

end RadiiPolynomial.Examples.Marchal.Internal.Validation
