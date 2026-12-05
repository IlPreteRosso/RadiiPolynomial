import RadiiPolynomial.Analysis.SequenceSpace.Legendre.Algebra
import RadiiPolynomial.Analysis.NormedAlgebra.FiniteDegreeRow

/-! Exact finite rational data in the weighted real Gaunt algebra. -/

namespace RadiiPolynomial.Legendre.Series

open MvPolyBridge.CompPoly

noncomputable section

variable {w : ℕ → ℝ} [PosWeight w]

/-- The real Legendre series described by a finite rational coefficient row. -/
abbrev decode (a : DegreeRow) : Series ℝ w := a.decode atom

private def coord (j : ℕ) : Series ℝ w →ₗ[ℝ] ℝ :=
  (lpOneAlg.coeffCLM j).toLinearMap.comp carrierIso.toLinearEquiv.toLinearMap

private theorem coord_apply (j : ℕ) (x : Series ℝ w) : coord j x = x.coeff j := rfl

private theorem coord_atom (i j : ℕ) :
    coord (w := w) j (atom i) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [coord_apply, coeff_atom]
  · simp [coord_apply, coeff_atom, h, Ne.symm h]

@[simp] theorem coeff_decode (a : DegreeRow) (j : ℕ) :
    (decode (w := w) a).coeff j = (a.coeff j : ℝ) :=
  a.coord_decode atom coord coord_atom j

/-- With the actual Legendre coordinate norms, the weighted rational mass is
exact. This theorem uses no Gaunt product or interval evaluation. -/
theorem norm_decode_eq_mass (a : DegreeRow) (wt : ℕ → ℚ) (hw : ∀ n, (wt n : ℝ) = w n) :
    ‖decode (w := w) a‖ = (FiniteSynthesis.mass (Finset.range a.size) wt a.coeff : ℝ) := by
  apply FiniteSynthesis.norm_eval_eq atom coord coord_atom
  change ‖decode (w := w) a‖ = ∑' i, ‖coord i (decode a)‖ * (wt i : ℝ)
  simpa only [coord_apply, hw] using norm_eq_tsum (decode (w := w) a)

/-- The Gaunt atom law gives interpretation of every expression with the
finite degree-table operations. -/
theorem exactDecoder [GauntWeight w] [WeightFloor w] :
    ExactDecoder (DegreeRow.ops gaunt) (decode (w := w)) :=
  DegreeRow.exactDecoder atom rfl (fun _ _ _ h => gaunt_eq_zero_of_add_lt h) atom_mul

end
end RadiiPolynomial.Legendre.Series
