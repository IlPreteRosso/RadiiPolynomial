import RadiiPolynomial.Certification.Witness
import RadiiPolynomial.Certification.Rational.Matrix
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Omega
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.NhdsWithin
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.Algebra
import RadiiPolynomial.Certification.RadiiPolynomialQ
import RadiiPolynomial.Certification.Rational.Frac
import RadiiPolynomial.Certification.Rational.Grid

/-!
# Certification facade

The facade exposes witness reductions (`Witness`), exact rational matrix/action
bridges (`Rational.Matrix`), grid checkers (`Rational.Frac`, `Rational.Grid`) and rational radii
polynomial checks (`RadiiPolynomialQ`). A file that calls LeanCert imports the LeanCert module it
uses.

The family faces `Certification.IVP.Taylor`, `Certification.IVP.Chebyshev` and
`Certification.PowerSeries.PolynomialZero` import their application discretizations and are
not part of this facade. Certificates import their family face directly, so a Taylor
certificate does not load the Chebyshev discretization.
-/
