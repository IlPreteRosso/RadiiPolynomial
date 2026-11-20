import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Operators.TailDiagonal

/-!
# The head realization and the raw preconditioner of the Fourier families

On the bilateral weighted complex carrier `X = WeightedLp ℤ (WeightedScalar ℂ m) 2` of a
positive weight `m` (`[PosWeight m]`) and a finite head `F : Finset ℤ`:
* the head realization `headOfRaw F f ∈ X` of a raw family `f : ℤ → ℂ` is the element with
  coefficients `1_F f` (`coeff_headOfRaw`; membership `memℓp_headOfRaw`, finite support);
* for a symbol `μ : ℤ → ℂ` and a head matrix `M : X →L[ℂ] X`, the raw preconditioner
  `rawA F μ M f n = coeff (M (headOfRaw F f)) n + dₙ fₙ` with the tail symbol
  `d = tailSymbol ↑F μ` acts on raw families (raw codomain `ℤ → ℂ`).

Neither depends on the nonlinearity: the quadratic family (`Applications/Fourier/Quadratic.lean`)
and the family of degree `d` (`Applications/Fourier/Monomial.lean`) state their coefficient
identities `coeff (G a) = rawA (rawF a)` through them, and the rational leaves realize their
candidates through `headOfRaw`. Only the positivity of the weight is used.
-/

open scoped ENNReal NNReal

noncomputable section

namespace RadiiPolynomial.Fourier

open RadiiPolynomial RadiiPolynomial.WeightedLp

/-- The carrier `ℓ²_m(ℤ; ℂ)` of a weight `m`. -/
local notation "X[" m "]" => WeightedLp ℤ (WeightedScalar ℂ m) 2

variable {m : ℤ → ℝ} [PosWeight m]

variable (F : Finset ℤ) (μ : ℤ → ℂ) (M : X[m] →L[ℂ] X[m])

/-- A raw family restricted to the finite head is an element of `X`. -/
theorem memℓp_headOfRaw (f : ℤ → ℂ) :
    Memℓp (fun k => FiberTrivialization.equiv (E := WeightedScalar ℂ m) k
      (if k ∈ F then f k else 0)) 2 :=
  memℓp_gen (summable_of_ne_finset_zero (s := F) fun k hk => by
    rw [ite_eq_right hk, map_zero, norm_zero, ENNReal.toReal_ofNat, Real.zero_rpow two_ne_zero])

/-- **The head realization of a raw family**: the element with coefficients `1_F f`. -/
def headOfRaw (f : ℤ → ℂ) : X[m] := ⟨_, memℓp_headOfRaw F f⟩

/-- The head realization in coordinates. -/
@[simp] theorem coeff_headOfRaw (f : ℤ → ℂ) (k : ℤ) :
    coeff (headOfRaw (m := m) F f) k = if k ∈ F then f k else 0 :=
  coeff_mk_equiv _ _ k

/-- **The raw preconditioner** `A_raw f = M (J_F f) + d f` (raw output). -/
def rawA (f : ℤ → ℂ) (n : ℤ) : ℂ :=
  coeff (M (headOfRaw F f)) n + tailSymbol (F : Set ℤ) μ n * f n

end RadiiPolynomial.Fourier

end
