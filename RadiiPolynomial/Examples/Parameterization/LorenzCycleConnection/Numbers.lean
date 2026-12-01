import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.CycleObservation
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! The marks in the physical AB-to-AAB connection statement. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting

abbrev Spatial := Fin 3 → ℝ

noncomputable def lorenz (v : Spatial) : Spatial :=
  ![10*(v 1-v 0), v 0*(28-v 2)-v 1, v 0*v 1-(8/3)*v 2]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection

abbrev unstablePhaseCenter : ℚ := 45151773816024476/10^17
abbrev stablePhaseCenter : ℚ := 4853222143249178/10^16
abbrev flightCenter : ℚ := 2369116089087878/10^15

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection
