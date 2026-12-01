import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadDataReadback

/-! Read a symmetric finite Laurent coefficient table. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

theorem pDecoded_ofFn (N d : ℕ) (f : ℤ→ℤ×ℤ) :
    pDecoded (witnessExpr (Array.ofFn (fun i : Fin (2*N+1) =>
      f ((i.val:ℤ)-N)))) N d =
      paramSynth N (fun n => gauss (f n).1 (f n).2/(d:ℂ)) := by
  rw [pDecoded_table _ (by simp),paramSynth]
  simp only [Array.size_ofFn]
  apply Finset.sum_congr rfl
  intro j hj
  have hSize :
      j < (Array.ofFn (fun i : Fin (2*N+1) => f ((i.val:ℤ)-N))).size := by
    rw [Array.size_ofFn]
    exact Finset.mem_range.mp hj
  rw [Array.getElem?_eq_getElem hSize,Option.getD_some,Array.getElem_ofFn,div_eq_mul_inv,mul_comm]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
