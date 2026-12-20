import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.ColumnBounds

/-! The two atoms of a slot used by the returned columns: its head projection `projectAtom` and
its returned off-head column `offAtom`. -/

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.MatrixSoundness
noncomputable section
attribute [local irreducible] dim

def projectAtom (p : Slot) : Head seriesWeight :=
  match indexOf p with
  | some j => lpOneAlg.single j 1
  | none => 0

def offAtom (o : Label) : Slot → State
  | .mode n j k => offColumn o n j k
  | _ => 0

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
