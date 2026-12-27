import RadiiPolynomial.Examples.Parameterization.KawaharaSoliton.Numbers

/-!
# An even solitary wave of the Kawahara equation: the native check

The list `checkList` of `Numbers` is evaluated here once. All later files use it through `check`.
-/

namespace RadiiPolynomial.Examples.Parameterization.KawaharaSoliton

/-- The 24 rational checks of the proof, by compiled evaluation. This is the only native check
of the example. -/
theorem checks : checkList.all id = true := by native_decide

/-- The check with the number `i`. -/
theorem check (i : ℕ) (h : i < checkList.length := by decide) : checkList[i] = true := by
  have := List.all_eq_true.1 checks _ (List.getElem_mem h)
  simpa using this

end RadiiPolynomial.Examples.Parameterization.KawaharaSoliton
