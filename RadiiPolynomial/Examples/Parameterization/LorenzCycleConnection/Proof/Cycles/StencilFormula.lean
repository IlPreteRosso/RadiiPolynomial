import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.FourierColumns

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix

deriving instance DecidableEq for Interaction

/-- Every potential coefficient of the derivative of a quadratic Fourier
interaction at a center of degree 100, in the computation's enumeration. -/
def stencilKeys : List (Fin 2 × Fin 201 × Fin 3) :=
  (List.finRange 2).flatMap fun b =>
    (List.finRange 201).flatMap fun m =>
      (List.finRange 3).map fun c => (b,m,c)

def toInteraction (v : Array GI) (n : Fin 2) (j : Fin 3) (key : Fin 2 × Fin 201 × Fin 3) : Option Interaction :=
  let (b,m,c) := key
  let shift := (m.val:Int)-100
  let z:=Joff v n j b c shift
  if z=0 then none else some ⟨b,c,shift,ceilMod z⟩

private def Exact (o : Label) : Prop := ∀ (n : Fin 2) (j : Fin 3),
  (stencil (center o) n j).toList = stencilKeys.filterMap (toInteraction (center o) n j)

theorem stencil_exact (o : Label) (n : Fin 2) (j : Fin 3) :
    (stencil (center o) n j).toList = stencilKeys.filterMap (toInteraction (center o) n j) := by
  have h : Exact o := by
    unfold Exact
    cases o <;> native_decide
  exact h n j

theorem joff_outside (v : Array GI) (n j b c : Nat) (m : Int) (hm : 100<m.natAbs) :
    Joff v n j b c m = 0 := by
  have hn : m ≠ 0 := by rintro rfl; norm_num at hm
  simp [Joff,fieldAt,show ¬m.natAbs≤100 by omega,hn]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
