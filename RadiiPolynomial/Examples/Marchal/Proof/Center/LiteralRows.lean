import RadiiPolynomial.Examples.Marchal.Proof.Center.AnchorRows
import RadiiPolynomial.Examples.Marchal.Proof.Center.PrimitiveNorm

/-! Two actual bounded residuals at the finite centre. Outside this
centre, the unbounded derivative remains in the raw graph equation. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial.Examples.Marchal.Internal.ResidualPerturbation
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Complex (I)
open scoped Matrix BigOperators

noncomputable section
set_option maxRecDepth 4096

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

set_option maxHeartbeats 1000000

def markedRows (D : ℤ → Family →L[ℂ] Family) (j : Fin 10) : Family :=
  let x := regenerated
  let ow := RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega
  let d (i : Fin 10) := D 1 (x i)
  let β := x 1
  let W := (x 9)^3
  let RW := (timeReflect (x 9))^3
  let grav (i : Fin 10) := W*d i + RW*D 2 (x i)
  ![firstM.value,meanM.value,gammaM.value,
    β-ow^2*x 3 + (ow*x 7+ow*x 7)+(grav 3+finiteDeriv (x 6)),
    -(ow^2*x 4)-(ow*x 6+ow*x 6)+(grav 4+finiteDeriv (x 7)),
    grav 5+finiteDeriv (x 8),
    finiteDeriv (x 3)-x 6,
    finiteDeriv (x 4)-x 7,
    finiteDeriv (x 5)-x 8,
    W*(d 3*d 6+d 4*d 7+x 0*(d 5*d 8))+finiteDeriv (x 9)+x 2] j

def literalAmbient : Ambient := WithLp.toLp 1 (markedRows exactDelta)

def dyadicAmbient : Ambient := WithLp.toLp 1 (markedRows roundedDelta)

private theorem derivative_at (j : Fin 10) (p : ℤ×ℤ) :
    toRealSeq (finiteDeriv (regenerated j)) p = timeDeriv (regenerated j) p := by
  unfold finiteDeriv timeDeriv
  rw [toRealSeq_diagCLM,derivSymbol]
  by_cases hp : p.1.natAbs≤70
  · rw [ite_eq_left hp]
  · have ht : ¬indexed 70 20 p := by
      rw [indexed_iff_abs]
      exact fun h => hp h.1
    simp [regenerated_coeff,ht,hp]

def finiteDerivativeRows (j : Fin 10) : Family :=
  ![0,0,0,finiteDeriv (regenerated 6),finiteDeriv (regenerated 7),finiteDeriv (regenerated 8),
    finiteDeriv (regenerated 3),finiteDeriv (regenerated 4),finiteDeriv (regenerated 5),
    finiteDeriv (regenerated 9)] j

private theorem exactDelta_two (f : Family) : exactDelta 2 f = delta 2 f := by
  simpa only [Int.cast_ofNat] using exactDelta_eq_delta (2:ℤ) f

set_option linter.unusedSimpArgs false in
theorem literalRow_value (j : Fin 10) :
    markedRows exactDelta j = finiteDerivativeRows j+lowerOrder regenerated j := by
  fin_cases j <;>
    simp only [markedRows,finiteDerivativeRows,lowerOrder,Matrix.cons_val_zero',
      Matrix.cons_val_succ',exactDelta_one,exactDelta_two,
      firstM_value,meanM_value,gammaM_value,map_pow,zero_add]
    <;> ring

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
