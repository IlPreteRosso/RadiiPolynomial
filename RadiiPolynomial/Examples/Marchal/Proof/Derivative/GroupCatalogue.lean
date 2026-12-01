import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueRecords
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueMetadata

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
set_option maxRecDepth 4096

theorem catalogue_metadata (i : Fin groupCount) :
    ((catalogue i).target,(catalogue i).observation,(catalogue i).factor,(catalogue i).k) =
      ((metadataAt i).1.1,(metadataAt i).1.2.1,(metadataAt i).1.2.2,(metadataAt i).2) := by
  fin_cases i <;> rfl

theorem catalogue_key (i : Fin groupCount) :
    ((catalogue i).target,(catalogue i).observation,(catalogue i).factor) = keyOfTable i := by
  exact congrArg (fun p : Fin 10 × Observation × Factor × ℕ => (p.1,p.2.1,p.2.2.1))
    (catalogue_metadata i)

theorem catalogue_average (i : Fin groupCount)
    (h : (catalogue i).observation=.average) : (catalogue i).k=0 := by
  have hm := catalogue_metadata i
  have hk := congrArg (fun p => p.2.2.2) hm
  have ho := congrArg (fun p => p.2.1) hm
  exact hk.trans (metadata_average i (ho.symm.trans h))

theorem catalogue_active (i : Fin groupCount) : (catalogue i).factor ≠ .frequency := by
  have h : (catalogue i).factor=(metadataAt i).1.2.2 :=
    congrArg (fun p : Fin 10 × Observation × Factor × ℕ => p.2.2.1) (catalogue_metadata i)
  rw [h]
  exact metadata_active i

theorem catalogue_atZero (i : Fin groupCount)
    (h : (catalogue i).observation=.atZero) : (catalogue i).k=0 := by
  have hm := catalogue_metadata i
  have hk := congrArg (fun p => p.2.2.2) hm
  have ho := congrArg (fun p => p.2.1) hm
  exact hk.trans (metadata_atZero i (ho.symm.trans h))

end RadiiPolynomial.Examples.Marchal.Internal.Validation
