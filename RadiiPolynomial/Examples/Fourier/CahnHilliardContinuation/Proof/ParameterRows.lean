import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.NormalizedSurjectivity
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.OperatorBounds

/-! The spatial head records finitely many rows in the real parameter
coefficient algebra. The parameter algebra retains both infinite index axes. -/

noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open RadiiPolynomial RadiiPolynomial.lpOneAlg

private theorem band_zero : SpatialBand 0 (0 : Family) := by
  intro n _
  simp [toRealSeq_zero]

private theorem band_one : SpatialBand 0 (1 : Family) := by
  intro n hn
  rw [one_eq_single_zero,toRealSeq_single,ite_eq_right]
  intro h
  simp [h] at hn

private theorem cosine_zero : CosineFamily (0 : Family) := by
  constructor <;> simp [toRealSeq_zero]

private theorem cosine_neg {x : Family} (h : CosineFamily x) : CosineFamily (-x) := by
  have h0 := (cosine_zero).sub h
  simpa only [zero_sub] using h0

def parameterRing : Subring Family where
  carrier := {a | CosineFamily a ∧ SpatialBand 0 a}
  zero_mem' := ⟨cosine_zero,band_zero⟩
  one_mem' := ⟨CosineFamily.one,band_one⟩
  add_mem' hx hy := ⟨hx.1.add hy.1,hx.2.add hy.2⟩
  mul_mem' hx hy := ⟨hx.1.mul hy.1,hx.2.mul hy.2⟩
  neg_mem' hx :=
    ⟨cosine_neg hx.1, by simpa only [zero_sub] using band_zero.sub hx.2⟩

private def projectRowColumn (j : ℤ) (n : Grid) : Family :=
  if n.1=j then familyAtom (0,n.2) else 0

def projectRow (j : ℤ) : Family →L[ℂ] Family :=
  liftCLM (projectRowColumn j) 1 fun n => by
    rw [WeightedScalar.fiberTrivialization_weight,unitWeight,mul_one,projectRowColumn]
    split_ifs <;> simp [norm_familyAtom]

private theorem projectRow_atom (j : ℤ) (n : Grid) :
    projectRow j (familyAtom n) = projectRowColumn j n := by simp [projectRow]

theorem projectRow_coeff (j : ℤ) (x : Family) (n : Grid) :
    toRealSeq (projectRow j x) n = if n.1=0 then toRealSeq x (j,n.2) else 0 := by
  let read := (coeffCLM n : Family →L[ℂ] ℂ).comp (projectRow j)
  let expected : Family →L[ℂ] ℂ := if n.1 = 0 then coeffCLM (j,n.2) else 0
  have hr : read = expected := by
    apply continuousLinearMap_ext
    intro i
    rcases n with ⟨a,b⟩
    rcases i with ⟨c,d⟩
    by_cases ha : a = 0 <;> by_cases hc : c = j <;>
      simp [read, expected, projectRow_atom, projectRowColumn, toRealSeq_single,
        toRealSeq_zero, ha, hc, show j = c ↔ c = j from eq_comm]
  have h := congrArg (fun L : Family →L[ℂ] ℂ => L x) hr
  by_cases hn : n.1 = 0 <;> simpa [read, expected, hn] using h

theorem projectRow_parameter {x : Family} (hx : CosineFamily x) (j : ℤ) :
    projectRow j x ∈ parameterRing := by
  refine ⟨?_,?_⟩
  · constructor
    · intro n; simp [projectRow_coeff,neg_eq_zero]
    · intro n
      simp only [projectRow_coeff]
      rw [hx.param₁ (j,n.2)]
    · intro n
      simp only [projectRow_coeff]
      rw [hx.param₂ (j,n.2)]
    · intro n
      rw [projectRow_coeff]
      split_ifs <;> simp [hx.real]
  · intro n hn
    rw [projectRow_coeff,ite_eq_right (by intro h; simp [h] at hn)]

abbrev ParameterRows := Fin 21 → parameterRing

def cosineHeadRead : CosineCoefficients →+ ParameterRows where
  toFun x j := ⟨projectRow (j.val:ℤ) (x:Family),projectRow_parameter (cosine_state x) _⟩
  map_zero' := by
    funext j
    apply Subtype.ext
    exact map_zero (projectRow (j.val:ℤ))
  map_add' x y := by
    funext j
    apply Subtype.ext
    exact map_add (projectRow (j.val:ℤ)) (x:Family) (y:Family)

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
