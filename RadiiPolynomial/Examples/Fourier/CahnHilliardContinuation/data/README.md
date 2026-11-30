# Numerical data for the pinched Cahn–Hilliard chart

The chart and equation come from §4.1, equations (54)–(57) and Figures 6–7. The spatial cutoff is 20. The regenerated center uses degree 24 in both parameter coordinates. The enclosure of radius 0.0000411693 is relative to this center. [Breden and Hénot](https://arxiv.org/html/2609.22689v1#S4.SS1).

Each line of both hex tables encodes one finite binary64 number, interpreted as an exact rational dyadic. In `center.hex`, the spatial index varies fastest, then the first parameter index and the second parameter index. In `inverse.hex`, the output spatial index varies fastest, then the input spatial index and the two parameter indices. Every stored index starts at zero.

The norm sums over signed indices. A positive index in any row has multiplicity two. A nonzero spatial input column also has norm two, so the norm of an inverse column divides its signed output mass by this input multiplicity.

The two hex tables are the numerical input. During compilation, Lean reconstructs the signed integer coefficients of the residual, derivative multiplier and exceptional head columns from their packed polynomial products. The proof checks each reconstructed table against its defining product and bounds the coefficient sizes before using it in the Banach algebra. [Witness reconstruction](../Proof/WitnessData.lean), [residual and inverse image](../Proof/PackedY.lean), [derivative multiplier](../Proof/PackedDerivative.lean), [exceptional columns](../Proof/PackedExceptional.lean).

The Julia program that regenerates the center and the finite inverse, with its project and manifest, is in the reader folder. [Regeneration](../../../../../verification/comparator/Fourier/CahnHilliardContinuation/regeneration/README.md)
