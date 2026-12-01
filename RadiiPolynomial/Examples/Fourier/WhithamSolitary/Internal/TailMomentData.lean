import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.HeadGrids
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PackedRows
import Mathlib.Tactic
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary
open RadiiPolynomial.PackedPolynomial

def weightDen : WaveCase → ℕ
  | .gravityCase => gravityTailDen | .capillaryCase => 1
def weightData : WaveCase → Array ℤ
  | .gravityCase => gravityTailNum | .capillaryCase => #[1]

def rawMode (N : ℕ) (a : Array ℤ) (m : ℤ) : ℤ :=
  if m.natAbs≤N then a[m.natAbs]?.getD 0 else 0

private def bilateral (N : ℕ) (a : Array ℤ) (q : ℕ) : Array ℤ :=
  Array.ofFn fun r : Fin (2*N+1) =>
    let m := (r.val:ℤ)-(N:ℤ)
    m^q * rawMode N a m

private def balancedDigits (bits : ℕ) (z : ℤ) (length : ℕ) : ℕ → Array ℤ
  | 0 => #[z]
  | depth+1 =>
    if length≤1 then #[z] else
      let first:=length/2
      let shift:=bits*first
      let hi:=z >>> shift
      let lo:=z-(hi <<< shift)
      let carry:=if lo≥((1:ℤ) <<< (shift-1)) then 1 else 0
      let top:=hi+carry
      balancedDigits bits (z-(top <<< shift)) first depth ++ balancedDigits bits top (length-first) depth

structure MomentData where
  coeff : Array ℤ
  weight : Array ℤ
  weightedCenter : Array ℤ

def momentData (w : WaveCase) (q : ℕ) : MomentData := Id.run do
  let N:=w.data.order
  let left:=bilateral N (weightData w) 0
  let right:=bilateral N (centerNums w) q
  let bits := 600
  let z:= (table left 0 12).packed bits * (table right 0 12).packed bits
  let coeff:=balancedDigits bits z (4*N+1) 13
  return ⟨coeff,left,right⟩

def MomentData.valid (d : MomentData) (N : ℕ) : Bool :=
  decide (d.coeff.size = 4*N+1 ∧ d.weight.size=2*N+1 ∧ d.weightedCenter.size=2*N+1) &&
    checkedRow d.weight d.weightedCenter d.coeff 12 600

theorem actual_moments_checked (w : WaveCase) (q : Fin 3) :
    (momentData w q.val).valid w.data.order = true := by
  cases w <;> fin_cases q <;> native_decide

def momentAt (w : WaveCase) (q : Fin 3) (m : ℤ) : ℤ :=
  if m.natAbs≤2*w.data.order then
    (momentData w q.val).coeff[(m+2*w.data.order).toNat]?.getD 0 else 0

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
