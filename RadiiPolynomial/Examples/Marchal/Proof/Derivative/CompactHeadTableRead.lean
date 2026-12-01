import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ParamDecodeGrid

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

theorem pDecoded_derivativeCell (table : Array (ℤ×ℤ)) (col : ℕ) (i : Fin activeRows) :
    pDecoded (derivativeCell table col i) 100 returnGrid =
      paramSynth 100 (fun n =>
        let a := table[(col*activeRows+i.val)*101+n.natAbs]!
        gauss a.1 a.2/(returnGrid:ℂ)) := by
  let f : ℤ→ℤ×ℤ := fun n => table[(col*activeRows+i.val)*101+n.natAbs]!
  exact pDecoded_ofFn 100 returnGrid f

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
