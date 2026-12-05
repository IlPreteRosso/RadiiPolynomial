import RadiiPolynomial.Algebra.Polynomial.CompPoly.Core

/-! # An exact polynomial system and its right-hand side

The coordinate algebra, polynomial system and right-hand side determine the
solution predicate before choosing any centre, inverse matrix or enclosure.
-/
namespace MvPolyBridge.CompPoly

variable {R S : Type*} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]
  {n : ℕ} {ι : Type*}

/-- A tuple solves all the specified equations in the chosen coordinate algebra. -/
def SystemSolves (P : ι → CompPoly n) (b : ι → R) (x : Fin n → R) : Prop :=
  ∀ i, (P i).evalBanach x = b i

/-- Algebraic transport of a solution. A numerical ball or uniqueness class
needs a separate argument when the coordinate algebra changes. -/
theorem SystemSolves.map {P : ι → CompPoly n} {b : ι → R} {x : Fin n → R}
    (h : SystemSolves P b x) (φ : R →ₐ[ℝ] S) :
    SystemSolves P (fun i => φ (b i)) (fun i => φ (x i)) :=
  fun i => (map_evalBanach φ (P i) x).symm.trans (congrArg φ (h i))

end MvPolyBridge.CompPoly
