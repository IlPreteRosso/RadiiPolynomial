import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Basic
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Derivative
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Omega
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Evaluation
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.FiniteArray
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.EvaluationDerivative
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Aeval
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Disk
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Primitive
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Substitution
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.ProductSlice
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.EvalC
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.AnalyticExt
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Analytic
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Public API for geometrically weighted sequence spaces and power-series evaluation,
real and complex evaluation arrows (`Geometric.Aeval`, `Geometric.EvalC`), the primitive
`geomPrimitive` (`Geometric.Primitive`), the change of a series under
substitution (`Geometric.Substitution`), the Taylor time slice `geomSlice` of the product
carrier (`Geometric.ProductSlice`), and full-disc real
and complex analyticity of realizations (`Geometric.Analytic`). -/
