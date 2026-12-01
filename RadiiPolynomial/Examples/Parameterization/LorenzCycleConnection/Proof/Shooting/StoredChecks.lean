import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.StoredJets

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
theorem checked_stored_state : ∀ j : Fin 160, ∀ wide : Bool, StoredStateOK j wide := by
  native_decide
theorem checked_stored_var : ∀ j : Fin 160, ∀ k : Fin 3, StoredVarOK j k := by
  native_decide
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
