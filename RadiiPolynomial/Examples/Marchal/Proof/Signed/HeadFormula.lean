import RadiiPolynomial.Examples.Marchal.Proof.Signed.RawData
import Mathlib.Data.Rat.Floor

/-! The input layout and the head multiplication from the author matrix.
Rows are in symmetry-reduced time coordinates. Parameter multiplication is
ordinary Laurent convolution of the even bilateral coefficients. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

open RadiiPolynomial.PackedPolynomial
open RadiiPolynomial.Examples.Marchal.Internal.PackedGamma
open Polynomial
open scoped Polynomial BigOperators

abbrev activeRows : ℕ := 286

/-- Exactly the author order a, β, α, EvenCos, EvenSin, OddCos,
EvenSin, EvenCos, OddSin, EvenFourier. -/
def layout : Array (Fin 10 × ℤ) :=
  let row (j : Fin 10) (f : ℕ → ℤ) (count : ℕ) :=
    (List.range count).map fun k => (j,f k)
  List.toArray (([(0,0),(1,0),(2,0)] : List (Fin 10 × ℤ)) ++
    row 3 (fun k => 2*(k:ℤ)) 36 ++ row 4 (fun k => 2*(k:ℤ)+2) 35 ++
    row 5 (fun k => 2*(k:ℤ)+1) 35 ++ row 6 (fun k => 2*(k:ℤ)+2) 35 ++
    row 7 (fun k => 2*(k:ℤ)) 36 ++ row 8 (fun k => 2*(k:ℤ)+1) 35 ++
    row 9 (fun k => 2*(k:ℤ)-70) 71)

def headRaw (row : ℕ) : CExpr :=
  let (j,k) := layout[row]!
  let co := Array.ofFn fun n : Fin 241 =>
    let (a,b) := rawCoeff j k ((n.val:ℤ)-120)
    if j = 4 ∨ j = 6 ∨ j = 8 then (-b,a) else (a,b)
  witnessExpr co

def headInputs : Array CExpr := Array.ofFn (fun j : Fin activeRows => headRaw j.val)

def inverseExpr (arr : Array (ℤ × ℤ)) (row col : ℕ) : CExpr :=
  witnessExpr (Array.ofFn fun n : Fin 41 =>
    arr[(row*activeRows+col)*21+((n.val:ℤ)-20).natAbs]!)

def zeroExpr : CExpr := ⟨.const 0,.const 0⟩

/-- Add all signed polynomial products before computing a norm. -/
def headFormula (arr : Array (ℤ × ℤ)) (row : ℕ) : CExpr :=
  (List.finRange activeRows).foldl
    (fun a j => a.add ((inverseExpr arr row j.val).mul headInputs[j.val]!)) zeroExpr

def expectedHead (tab : Array (ℤ × ℤ)) (row : ℕ) : CExpr :=
  witnessExpr (Array.ofFn (fun n : Fin 281 => tab[row*281+n.val]!))

def packPair (e : CExpr) : ℤ × ℤ := (e.re.packed bits,e.im.packed bits)

def packedPlus (a b : ℤ×ℤ) : ℤ×ℤ := (a.1+b.1,a.2+b.2)
def packedMul (a b : ℤ×ℤ) : ℤ×ℤ := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)

private theorem packPlus_eq (a b : CExpr) :
    packPair (a.add b) = packedPlus (packPair a) (packPair b) := rfl

private theorem packMul_eq (a b : CExpr) :
    packPair (a.mul b) = packedMul (packPair a) (packPair b) := by
  simp [packPair, packedMul, CExpr.mul, Expr.packed, constMul, sub_eq_add_neg]

def packedInputs : Array (ℤ×ℤ) := headInputs.map packPair

private theorem packedInput_at (j : Fin activeRows) :
    packedInputs[j.val]! = packPair headInputs[j.val]! := by
  simp [packedInputs,headInputs,j.isLt]

def packedHead (arr : Array (ℤ×ℤ)) (row : ℕ) : ℤ×ℤ :=
  (List.finRange activeRows).foldl
    (fun a j => packedPlus a (packedMul (packPair (inverseExpr arr row j.val)) packedInputs[j.val]!))
    (0,0)

set_option maxRecDepth 4096 in
private theorem packedHead_eq (arr : Array (ℤ×ℤ)) (row : ℕ) :
    packedHead arr row = packPair (headFormula arr row) := by
  unfold packedHead headFormula
  suffices h : ∀ (l : List (Fin activeRows)) (c : CExpr),
      l.foldl (fun a j =>
        packedPlus a (packedMul (packPair (inverseExpr arr row j.val)) packedInputs[j.val]!))
        (packPair c) =
      packPair (l.foldl (fun a j => a.add ((inverseExpr arr row j.val).mul headInputs[j.val]!)) c) by
    exact h _ zeroExpr
  intro l
  induction l with
  | nil => intro c; rfl
  | cons j t ih =>
    intro c
    have h : packedPlus (packPair c)
        (packedMul (packPair (inverseExpr arr row j.val)) packedInputs[j.val]!) =
        packPair (c.add ((inverseExpr arr row j.val).mul headInputs[j.val]!)) := by
      rw [packedInput_at, ← packMul_eq, ← packPlus_eq]
    simp only [List.foldl_cons, h]
    exact ih (c.add ((inverseExpr arr row j.val).mul headInputs[j.val]!))

def agreesUsing (e w : Expr) (p : ℤ) : Prop :=
  ((e.add (constMul (-1) w)).sizeBound < (2:ℤ)^bits) ∧ p = w.packed bits

instance (e w : Expr) (p : ℤ) : Decidable (agreesUsing e w p) := by
  unfold agreesUsing
  infer_instance

private theorem agreesUsing_sound {p : ℤ} {e w : Expr}
    (h : agreesUsing e w p) (hp : p = e.packed bits) : e.poly = w.poly := by
  apply agrees_sound
  refine ⟨h.1, ?_⟩
  simp only [Expr.packed,constMul]
  rw [← hp, h.2]
  ring

def headRowCheck (arr tab : Array (ℤ × ℤ)) (i : ℕ) : Prop :=
  let f := headFormula arr i
  let w := expectedHead tab i
  let p := packedHead arr i
  agreesUsing f.re w.re p.1 ∧ agreesUsing f.im w.im p.2

instance (arr tab : Array (ℤ × ℤ)) (i : ℕ) : Decidable (headRowCheck arr tab i) := by
  unfold headRowCheck
  infer_instance

set_option maxRecDepth 4096 in
theorem headRowCheck_sound {arr tab : Array (ℤ × ℤ)} {i : ℕ}
    (h : headRowCheck arr tab i) :
    (headFormula arr i).re.poly = (expectedHead tab i).re.poly ∧
    (headFormula arr i).im.poly = (expectedHead tab i).im.poly := by
  unfold headRowCheck at h
  have hRe : (packedHead arr i).1 = (headFormula arr i).re.packed bits :=
    congrArg Prod.fst (packedHead_eq arr i)
  have hIm : (packedHead arr i).2 = (headFormula arr i).im.packed bits :=
    congrArg Prod.snd (packedHead_eq arr i)
  exact ⟨agreesUsing_sound h.1 hRe, agreesUsing_sound h.2 hIm⟩

abbrev headWeightDenom : ℕ := 10^70

def headWeightNum (row : ℕ) : ℕ :=
  let (j,k) := layout[row]!
  let sym := if j.val < 3 ∨ j=9 ∨ k=0 then 1 else 2
  sym * 11^k.natAbs*10^(70-k.natAbs)

def headGroupNumerator (off count : ℕ) (tab : Array (ℤ × ℤ)) : ℕ :=
  (List.range count).foldl (fun acc i =>
    let row := (List.range 281).foldl (fun s n =>
      let x := tab[i*281+n]!
      s+x.1.natAbs+x.2.natAbs) 0
    acc+headWeightNum (off+i)*row) 0

end RadiiPolynomial.Examples.Marchal.Internal.Residual
