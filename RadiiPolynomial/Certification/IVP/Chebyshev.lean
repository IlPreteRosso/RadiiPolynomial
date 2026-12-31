import RadiiPolynomial.Certification.IVP.Chebyshev.QLayer
import RadiiPolynomial.Certification.IVP.Chebyshev.Common
import RadiiPolynomial.Certification.IVP.Chebyshev.Y0Z0
import RadiiPolynomial.Certification.IVP.Chebyshev.TC
import RadiiPolynomial.Certification.IVP.Chebyshev.Z1
import RadiiPolynomial.Certification.IVP.Chebyshev.Face
import RadiiPolynomial.Certification.IVP.Chebyshev.Kernel.QLayer
import RadiiPolynomial.Certification.IVP.Chebyshev.Kernel.Face
import RadiiPolynomial.Certification.IVP.Chebyshev.Proposal
import RadiiPolynomial.Certification.IVP.Chebyshev.Kernel.Cached
import RadiiPolynomial.Certification.IVP.Chebyshev.Generated
import RadiiPolynomial.Certification.IVP.Chebyshev.Physical

/-!
# Chebyshev certification adapter

Exact-ℚ clauses for the standard Chebyshev IVP bundle `ChebyshevIVP.ChebyshevData` and a
`CompPoly` system, with their soundness at every real realization. This facade imports the
twelve modules of `Certification/IVP/Chebyshev/`; they import the Chebyshev discretization
through its narrow owner `Applications/IVP/Chebyshev/Polynomial` (`Physical` also imports the
analytic modules beside it) and the exact-rational certification layer; no reusable module below
`Certification` imports them.

## Modules

1. `QLayer`: `radiusF`, `MY`, `Y₀Q`, `SnormQ` — the computable ℚ quantities of the residual and
   of the symmetrized candidate.
2. `Common`: `FCe` and the basis-direction row facts (`FCseq_single_nat`, …) shared by `TC`
   and `Z1`.
3. `Y0Z0`: the rational residual and norm of the symmetrized centre. Finite
   defect soundness is shared with Taylor in `Certification.IVP.HeadData`.
4. `TC` (`Z₂`): the `TC` column norms `TCcolQ`, `TCcolNormQ`, `TCblockGen`, `TCnormGen`; the
   operator bound `d.TC_norm_le_gen` and `d.Z₂_le_of_Q`.
5. `Z1` (`Z₁`): the leakage columns `jacColQ`, `DcolAux`, `colNormAux`, `chebColNormQ`,
   `Mfar`, `rowA0Q`, `epsBlockGen`, `epsGen`; the hypotheses `d.Z₁_hneg`, `d.Z₁_htail`,
   `d.Z₁_hDφ`, `d.Z₁_hfin` of `chebyshev_Z₁_le_relaxed`, and `d.Z₁_le_of_Q`.
6. `Face`: the family face: `ChebCertQ` (the certificate numbers and override slots),
   `ChebCertQ.Checks` (all obligations as one ℚ-decidable conjunction) and `d.certify`.
7. `Kernel/QLayer`: the clipped Laurent interpreter `evalFast` (`evalFast_eq`), the sparse
   leakage columns `colNormS` (`colNormS_eq`), the closed-form `TC` rows `TCnormF`
   (`TCnormF_eq`).
8. `Kernel/Face`: the kernel-scale obligations `ChebCertQ.ChecksK` (with a `DefectBy` slot for
   `Z₀` and per-block leakage data `E`), `checks_of_checksK` and the family face `d.certifyK`.

9. `Proposal`: `comparisonColumns` generates the coupled comparison head in the
   checked orientation. `proposeInverse` and `columnsOfArray` produce return
   columns for the same defect and leakage checks used with imported data.
10. `Kernel/Cached`: the residual, the comparison and the leakage columns read from one table of the
   field and its first partial derivatives at the centre (`Cached.rows`), equal to the uncached
   quantities.
11. `Generated`: the head from the field, the centre and the weight (`IVP.HeadData.forChebyshev`),
   the certificate numbers and the radius of any head (`ChebCertQ.ofHead`), and `checksK_ofHead`:
   for a positive weight and a `Z₀` that satisfies the defect clause, an accepted record satisfies
   `ChebCertQ.ChecksK`.
12. `Physical`: from a ball and the raw rows to the trajectory, its computed bound, its uniqueness
   and the error against the centre polynomial (`d.physical_of_rows`).

Imports: `QLayer → Y0Z0 → {TC, Z1} → Face → Kernel/Face`, `Common → {TC, Z1}`,
`{TC, Z1} → Kernel/QLayer → {Kernel/Face, Proposal}`, `Proposal → Kernel/Cached → Generated`,
`Kernel/Face → Generated`; `TC` and `Z1` are independent, and `Physical` imports none of the others.
-/
