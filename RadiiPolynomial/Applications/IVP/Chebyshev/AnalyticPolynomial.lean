import RadiiPolynomial.Analysis.Calculus.ODEUniqueness
import RadiiPolynomial.Applications.IVP.Chebyshev.Analytic
import RadiiPolynomial.Applications.IVP.Chebyshev.Polynomial
import RadiiPolynomial.Applications.IVP.VectorField

/-!
# Polynomial raw rows and Chebyshev solutions

The CompPoly evaluation identity supplies the physical field. The caller
can provide a coefficient root with its ball and raw rows, or pass the
certificate to `ChebyshevData.physical_of_certified`, which selects the root
through `certifiedOneSidedRoot`. The analytic extension can use the same root.
Physical competitors are continuous on the closed interval and have the
required one-sided derivative.
-/

open RadiiPolynomial MvPolyBridge Set Metric

noncomputable section

namespace ChebyshevIVP

/-- A certified solution of a polynomial system on `[-1, 1]` is the only trajectory with its
initial value. A competitor is continuous on `[-1, 1]` and has the prescribed right derivative on
`[-1, 1)`; no bound is asked. -/
theorem IsSolution.eqOn_of_compPoly {L : ℕ} {f : Fin L → CompPoly L}
    {p : Fin L → ℝ} {R : ℝ} {g u : ℝ → Fin L → ℝ}
    (hu : IsSolution (IVP.vectorField f) p R u) (h0 : g (-1) = p)
    (hc : ContinuousOn g (Icc (-1 : ℝ) 1))
    (hg : ∀ t ∈ Ico (-1 : ℝ) 1, HasDerivWithinAt g (IVP.vectorField f (g t)) (Ici t) t) :
    EqOn g u (Icc (-1 : ℝ) 1) :=
  (eqOn_Icc_of_lipschitzOnWith_nhds (fun t _ => IVP.locallyLipschitz_vectorField f (u t))
    hu.cont hc hu.solves hg (hu.init.trans h0.symm)).symm

namespace ChebyshevData

variable {ν : PosReal} {L N : ℕ} [NeZero L] [Fact (1 ≤ (ν : ℝ))]
  (d : ChebyshevData ν L N) (f : Fin L → CompPoly L) (p : Fin L → ℝ)

omit [NeZero L] in
/-- Interpret the polynomial field on a specified raw root with a proved
evaluator bound. The returned trajectory uses exactly that root. -/
theorem x_sol_isSolution_of_compPoly_of_rows_of_evalBound
    {a : XCheb ν L} {r₀ R : ℝ} (C : NNReal)
    (h_eval : ∀ (t : ℝ) (ht : |t| ≤ 1),
      ‖(l1Chebyshev.evalAtCLM t ht : l1Chebyshev ν →L[ℝ] ℝ)‖ ≤ (C : ℝ))
    (hball : a ∈ closedBall d.abar r₀)
    (hrows : ∀ l k, chebyshevIvpCoeffs (banachField f) p a l k = 0)
    (hR : (C : ℝ) * (‖d.abar‖ + r₀) ≤ R) :
    IsSolution (IVP.vectorField f) p R (x_sol a) :=
  d.x_sol_isSolution_of_rows_of_evalBound (banachField f) p (IVP.vectorField f) a C
    h_eval (fun l _ ht => CompPoly.Chebyshev.eval_eval (f l) a (abs_le.mpr ht)) hball hrows hR

/-- Return the polynomial IVP trajectory of the certificate's selected one-sided root and
show that it is the only trajectory with this initial value. `R` bounds the certified trajectory
only. The witness also retains the original coefficient ball and raw rows through
`certifiedOneSidedRoot`. -/
theorem physical_of_certified {r₀ R : ℝ}
    (h : (∃! a ∈ closedBall d.abar r₀, d.G (banachField f) p a = 0) ∧
      finiteBlockMatrixNorm ν d.defect.finBlock < 1)
    (C : NNReal)
    (h_eval : ∀ (t : ℝ) (ht : |t| ≤ 1),
      ‖(l1Chebyshev.evalAtCLM t ht : l1Chebyshev ν →L[ℝ] ℝ)‖ ≤ (C : ℝ))
    (hR : (C : ℝ) * (‖d.abar‖ + r₀) ≤ R) :
    let u := x_sol (oneSidedEmbed (d.certifiedOneSidedRoot (banachField f) p h).val)
    IsSolution (IVP.vectorField f) p R u ∧
      ∀ g : ℝ → Fin L → ℝ, g (-1) = p → ContinuousOn g (Icc (-1 : ℝ) 1) →
        (∀ t ∈ Ico (-1 : ℝ) 1, HasDerivWithinAt g (IVP.vectorField f (g t)) (Ici t) t) →
        EqOn g u (Icc (-1 : ℝ) 1) := by
  let b := d.certifiedOneSidedRoot (banachField f) p h
  have hs := d.x_sol_isSolution_of_compPoly_of_rows_of_evalBound f p C h_eval
    b.property.1 b.property.2 hR
  exact ⟨hs, fun _ => hs.eqOn_of_compPoly⟩

end ChebyshevData

end ChebyshevIVP

end
