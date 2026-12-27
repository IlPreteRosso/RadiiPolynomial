import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization.Arithmetic
import RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization.Numbers

/-!
# A renormalization operator for Lorenz maps: the finite checks

The ten rational checks of the proof, each by compiled evaluation: the domain conditions (`c_ok`,
`c_ok0`), the columns of the defect (`c_head`, `c_tail`, `c_inf`), the norm of the approximate
inverse (`c_A`), the image of the centre (`c_Y`), the distance to the twenty decimals (`c_dist`),
the scale (`c_lam`) and the value `f(0)` (`c_f0`).
-/

namespace RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization

/-- The bound of the approximate inverse. -/
def CA : ℚ := 60

/-- The bound of the defect. -/
def Zq : ℚ := 1 / 2

/-- The bound of the image of the centre. -/
def Yq : ℚ := 1 / (4 * 10 ^ 9)

/-- The component of a head position. -/
def comp10 (j : Fin 20) : Fin 2 := ⟨j.val / 10, by omega⟩

/-- The degree of a head position. -/
def deg10 (j : Fin 20) : ℕ := j.val % 10

/-- The domain conditions of the three expressions. -/
def okAll (r : ℚ) : Bool := ok cen r eL && ok cen r eR1 && ok cen r eR2

/-- One of two balls. -/
def pick (B₀ B₁ : Ball) (i : Fin 2) : Ball := if i = 0 then B₀ else B₁

/-- Head coefficients of the column `j`. -/
def nQ (j : Fin 20) (B₀ B₁ : Ball) (k : Fin 20) : ℚ :=
  (if k = j then lam0 else 0) + (pick B₀ B₁ (comp10 k)).p.getD (deg10 k) 0

/-- The part of a ball outside the head. -/
def tailB (B : Ball) : ℚ := l1 (B.p.drop 10) + B.e

/-- The defect of the head column `j`. -/
def HeadOK (j : Fin 20) (B₀ B₁ : Ball) : Prop :=
  ∑ i : Fin 20, |(if i = j then 1 else 0) - ∑ k : Fin 20, mQ i k * nQ j B₀ B₁ k| +
    CA * (tailB B₀ + tailB B₁) ≤ Zq

instance (j : Fin 20) (B₀ B₁ : Ball) : Decidable (HeadOK j B₀ B₁) := by
  unfold HeadOK; infer_instance

/-- The remainder of the column of degree `k`. -/
def remF (i₀ : Fin 2) (k : ℕ) (i : Fin 2) : Ball := remB cen rad lam0 i₀ (colFin i₀ k) i

/-- The remainder of all columns of degree at least `m`. -/
def remI (i₀ : Fin 2) (m : ℕ) (i : Fin 2) : Ball := remB cen rad lam0 i₀ (colInf i₀ m) i

/-! Columns `k < 10` form the head, `10 ≤ k < 20` are computed one by one, `20 ≤ k` together. -/

/-- The check of a head column. -/
def headCol (j : Fin 20) : Bool :=
  decide (HeadOK j (remF (comp10 j) (deg10 j) 0) (remF (comp10 j) (deg10 j) 1))

/-- The check of the column of degree `10 + k`. -/
def tailCol (i₀ : Fin 2) (k : ℕ) : Bool :=
  decide (CA * (mag (remF i₀ (10 + k) 0) + mag (remF i₀ (10 + k) 1)) ≤ Zq)

/-- The check of the columns of degree at least 20. -/
def tailInf (i₀ : Fin 2) : Bool :=
  decide (CA * (mag (remI i₀ 20 0) + mag (remI i₀ 20 1)) ≤ Zq)

/-- The decimals of `aHead`, as a list. -/
def aL : List ℚ := [-0.75194431, -2.53490312, 0.29815187, 0.09032853, -0.00723983,
    -0.00088389, 0.00010631, -0.00000041, -0.00000108, 0.00000008]

/-- The decimals of `bHead`, as a list. -/
def bL : List ℚ := [6.24308909, -2.12610125, 0.16458248, 0.05256530, -0.01852247,
    0.00323696, -0.00028315, -0.00003266, 0.00001773, -0.00000331]

/-- The two lists. -/
def refL (i : Fin 2) : List ℚ := if i = 0 then aL else bL

/-- The value `f(0)`. -/
def eF0 : E := .app 0 (.con (-sInv))

theorem c_ok : okAll rad = true := by native_decide
theorem c_ok0 : okAll 0 = true := by native_decide
theorem c_head : ∀ j : Fin 20, headCol j = true := by native_decide
theorem c_tail : ∀ (i₀ : Fin 2) (k : Fin 10), tailCol i₀ k = true := by native_decide
theorem c_inf : ∀ i₀ : Fin 2, tailInf i₀ = true := by native_decide
theorem c_A : ∀ j : Fin 20, ∑ i, |mQ i j| ≤ CA := by native_decide
theorem c_Y : CA * (mag (resB cen 0 0) + mag (resB cen 0 1)) ≤ Yq := by native_decide
theorem c_dist : ∀ i : Fin 2, l1 (padd (cen i) (psmul (-1) (refL i))) + rad ≤ 1 / 20000 := by
  native_decide
theorem c_lam : mag (badd (encl cen rad eL) ⟨[-lam0], 0⟩) ≤ 1 / 100 := by native_decide
theorem c_f0 : ok cen rad eF0 = true ∧ mag (encl cen rad eF0) ≤ 7 / 10 := by native_decide

end RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization
