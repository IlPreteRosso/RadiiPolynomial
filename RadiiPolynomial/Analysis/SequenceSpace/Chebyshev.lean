import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Scalar
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Algebra
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Symmetrize
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.UConversion
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Bordered
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.UnitLift
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Annulus
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.AnchoredPrimitive
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.ComplexEvaluation
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.FiniteRow
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.ProductSlice
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Evaluation
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.SymmetricSubalgebra
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Galerkin
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.EvaluationBounds
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Spectrum
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.OneSided
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Separation

/-! Public API for the bilateral Chebyshev weighted sequence algebra, its Laurent evaluation on
the closed annulus (`Chebyshev.UnitLift`), its scalar characters (`Chebyshev.Annulus`), its
primitive anchored at `−1` (`Chebyshev.AnchoredPrimitive`), its complex evaluation on
`[-1, 1]` with the primitive as an integral and the separation of reflection-fixed elements
(`Chebyshev.ComplexEvaluation`), the separation of the elements with zero negative slots by the real
evaluation (`Chebyshev.Separation`), the comparison of a stored one-sided row with a polynomial in
stored rows (`Chebyshev.FiniteRow`), the Chebyshev time slice `chebSlice` of the product carrier
(`Chebyshev.ProductSlice`), the physical spectrum branch (`Chebyshev.Spectrum`:
classification, Bernstein ellipse, Bernstein's bound, holomorphy on the open ellipse), and the
finite Galerkin carrier `FνN` with its even padding and truncation (`Chebyshev.Galerkin`).
`Chebyshev/Spectrum/*` sits above `CrossGeometry/Joukowski`. -/
