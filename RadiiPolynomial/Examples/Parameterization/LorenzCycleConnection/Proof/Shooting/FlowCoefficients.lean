import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.LocalFlow

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.GridInterval

/-! Taylor coefficients and a finite differential-residual bound.
The same arithmetic expressions are used for real coefficients and
rational interval evaluation. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting

structure Arithmetic (A : Type) where
  const : ℚ → A
  add : A → A → A
  sub : A → A → A
  mul : A → A → A

namespace Arithmetic

def sum {A : Type} (op : Arithmetic A) (n : ℕ) (f : ℕ → A) : A :=
  ((List.range n).map f).foldr op.add (op.const 0)

def coeff {A : Type} (op : Arithmetic A) (v : Array (Fin 3 → A)) (k : ℕ) (i : Fin 3) : A :=
  (v[k]?.getD (fun _ => op.const 0)) i

def convolution {A : Type} (op : Arithmetic A) (u v : ℕ → A) (n : ℕ) : A :=
  op.sum (n+1) (fun k => op.mul (u k) (v (n-k)))

end Arithmetic

noncomputable def realArithmetic : Arithmetic ℝ :=
  ⟨(·:ℚ → ℝ),(·+·),(·-·),(·*·)⟩

def fieldCoeff {A : Type} (op : Arithmetic A) (v : ℕ → Fin 3 → A) (n : ℕ) : Fin 3 → A :=
  let x := fun k => v k 0
  let y := fun k => v k 1
  let z := fun k => v k 2
  ![op.mul (op.const 10) (op.sub (y n) (x n)),
    op.sub (op.sub (op.mul (op.const 28) (x n)) (y n)) (op.convolution x z n),
    op.sub (op.convolution x y n) (op.mul (op.const (8/3)) (z n))]

def variationCoeff {A : Type} (op : Arithmetic A)
    (c v : ℕ → Fin 3 → A) (n : ℕ) : Fin 3 → A :=
  let x := fun k => c k 0
  let y := fun k => c k 1
  let z := fun k => c k 2
  let a := fun k => v k 0
  let b := fun k => v k 1
  let d := fun k => v k 2
  ![op.mul (op.const 10) (op.sub (b n) (a n)),
    op.sub (op.sub (op.sub (op.mul (op.const 28) (a n)) (b n)) (op.convolution z a n))
      (op.convolution x d n),
    op.sub (op.add (op.convolution y a n) (op.convolution x b n))
      (op.mul (op.const (8/3)) (d n))]

def stateJet {A : Type} (op : Arithmetic A) (h : A) (x : Fin 3 → A) : ℕ → Array (Fin 3 → A)
  | 0 => #[x]
  | n+1 =>
    let prev := stateJet op h x n
    let c := fieldCoeff op (op.coeff prev) n
    let factor := op.mul h (op.const (1/((n:ℚ)+1)))
    prev.push (fun i => op.mul factor (c i))

def variationalJet {A : Type} (op : Arithmetic A) (h : A)
    (c : ℕ → Fin 3 → A) (j : Fin 3) : ℕ → Array (Fin 3 → A)
  | 0 => #[fun i => op.const (if i=j then 1 else 0)]
  | n+1 =>
    let prev := variationalJet op h c j n
    let d := variationCoeff op c (op.coeff prev) n
    let factor := op.mul h (op.const (1/((n:ℚ)+1)))
    prev.push (fun i => op.mul factor (d i))

def jetDegree : ℕ := 20

def centerTimeQ : ℚ := physicalCenterQ duration / 160

def timeBox (wide : Bool) : QInterval :=
  if wide then QInterval.around centerTimeQ ((1/10000000:ℚ)/160)
  else QInterval.point centerTimeQ

def initialBox (j : Fin 160) (wide : Bool) : Fin 3 → QInterval :=
  if wide then tube j nodeRadiusQ else fun i => QInterval.point (nodeQ j i)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
