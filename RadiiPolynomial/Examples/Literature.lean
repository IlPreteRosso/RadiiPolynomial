import RadiiPolynomial.Examples.Fourier.ComplexHeat.Face
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Face
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Face
import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection
import RadiiPolynomial.Examples.Marchal.PhysicalPath

/-!
# Examples from the literature

Five examples that follow computations of research papers. Each reads data files at compile time and
decides finite checks natively, so each takes minutes to hours to compile. They are maintained
members of the library and are built by this module:

`lake build RadiiPolynomial.Examples.Literature`

Neither `RadiiPolynomial.Examples` nor the root module imports this file, so the default build
does not compile them. A reader package for each is under `verification/comparator/`.
-/
