import RadiiPolynomial.Examples.Marchal.Proof.Anchor.PackedGamma
import RadiiPolynomial.Certification.Arithmetic.Rectangular

/-! Signed numerator expressions for the ten Marchal residual rows.
Time is the low coordinate of the 701-column rectangle. The parameter
coordinate is bilateral, with the Chebyshev mode used as a Laurent mode.
Each term carries its own two Laurent offsets and nonzero denominator;
addition aligns them before computing any signed cancellation. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

open RadiiPolynomial.PackedPolynomial
open RadiiPolynomial.Examples.Marchal.Internal.PackedGamma
open Polynomial
open scoped Polynomial

abbrev W : ℕ := 701
abbrev bits : ℕ := 896
def scaleNat : ℕ := 2^80
def commonDenom : ℕ := 16*scaleNat^8
def sqrt3Num : ℕ := 2093920942154385339393396

-- The dyadic delay approximation is within one unit in its last place.
theorem sqrt3_bracket : sqrt3Num^2 ≤ 3*scaleNat^2 ∧ 3*scaleNat^2 < (sqrt3Num+1)^2 := by
  norm_num [sqrt3Num, scaleNat]

structure CExpr where
  re : Expr
  im : Expr
  deriving Inhabited

def CExpr.add (a b : CExpr) : CExpr :=
  ⟨a.re.add b.re, a.im.add b.im⟩

def CExpr.scale (c : ℤ) (a : CExpr) : CExpr :=
  ⟨constMul c a.re, constMul c a.im⟩

def CExpr.mul (a b : CExpr) : CExpr :=
  ⟨(a.re.mul b.re).add (constMul (-1) (a.im.mul b.im)),
   (a.re.mul b.im).add (a.im.mul b.re)⟩

def CExpr.shift (q : ℕ) (e : CExpr) : CExpr :=
  ⟨Expr.shift q e.re, Expr.shift q e.im⟩

structure Rect where
  val : CExpr
  k : ℕ
  n : ℕ
  den : ℕ
  deriving Inhabited

def Rect.align (e : Rect) (k n den : ℕ) : CExpr :=
  (e.val.scale (den/e.den : ℕ)).shift (W*(n-e.n)+(k-e.k))

def Rect.add (a b : Rect) : Rect :=
  let k := max a.k b.k
  let n := max a.n b.n
  let d := max a.den b.den
  ⟨(a.align k n d).add (b.align k n d), k, n, d⟩

def Rect.mul (a b : Rect) : Rect :=
  ⟨a.val.mul b.val, a.k+b.k, a.n+b.n, a.den*b.den⟩

def Rect.scale (c : ℤ) (a : Rect) : Rect := {a with val := a.val.scale c}

def address (k n : ℕ) : ℕ := W*n+k

def make (k n den : ℕ) (a : ℤ → ℤ → ℤ × ℤ) : Rect :=
  let v := Array.ofFn fun i : Fin (address (2*k) (2*n)+1) =>
    if i.val % W ≤ 2*k then a ((i.val%W:ℕ):ℤ) ((i.val/W:ℕ):ℤ) else (0,0)
  ⟨⟨expressionTable (v.map Prod.fst), expressionTable (v.map Prod.snd)⟩, k, n, den⟩

def centered (k n den : ℕ) (a : ℤ → ℤ → ℤ × ℤ) : Rect :=
  make k n den (fun i j => a (i-k) (j-n))

/-- Exact 80-bit dyadic regeneration of the author's symmetry-marked data.
The positive time coefficients determine the reflected ones. -/
def center (j : ℕ) (k n : ℤ) : ℤ × ℤ :=
  if j < 3 then
    if k = 0 then (snap (interval (j+1) n), snap (interval (j+1) n true)) else (0,0)
  else
    let i := 4+141*(j-3)+70+k.natAbs
    let re := if j = 4 ∨ j = 6 ∨ j = 8 then 0 else snap (interval i n)
    let im := if j = 3 ∨ j = 5 ∨ j = 7 then 0 else snap (interval i n true)
    (re, if k < 0 then -im else im)

def band (j : ℕ) : ℕ := if j < 3 then 0 else 70
def x (j : ℕ) : Rect := centered (band j) 20 scaleNat (center j)
def reflectX (j : ℕ) : Rect := centered (band j) 20 scaleNat (fun k n => center j (-k) n)
def derivX (j : ℕ) : Rect :=
  centered (band j) 20 scaleNat fun k n =>
    let (a,b) := center j k n
    (-k*b, k*a)

def deltaX (step : ℤ) (j : ℕ) : Rect :=
  centered (band j) 20 (2*scaleNat^2) fun k n =>
    let m := (step*k) % 3
    if m = 0 then (0,0) else
    let s : ℤ := if m = 1 then (sqrt3Num : ℤ) else -(sqrt3Num : ℤ)
    let (a,b) := center j k n
    (3*scale*a-s*b, 3*scale*b+s*a)

def cube (a : Rect) : Rect := (a.mul a).mul a
def square (a : Rect) : Rect := a.mul a
def omega : Rect := centered 0 1 4 fun _ n => (if n = 0 then 2 else -1,0)

def firstAnchor : Rect :=
  centered 0 20 scaleNat fun _ n =>
    let modes := (List.range 141).map (fun k => center 5 ((k:ℤ)-70) n)
    ((modes.map Prod.fst).sum - if n = 0 then scale else 0, (modes.map Prod.snd).sum)

def meanAnchor : Rect := centered 0 20 scaleNat fun _ n => center 3 0 n

def gammaAnchor : Rect :=
  make 0 100 (scaleNat^5) (fun _ n => (expectedNum[n.toNat]?.getD 0,0))

def gravity (j : ℕ) : Rect :=
  ((cube (x 9)).mul (deltaX 1 j)).add ((cube (reflectX 9)).mul (deltaX 2 j))

def force (j : ℕ) : Rect :=
  let r := (gravity j).add (derivX (j+3))
  if j = 3 then
    let z := r.add (((square omega).mul (x 3)).scale (-1))
    let y := z.add ((omega.mul (x 7)).scale 2)
    (x 1).add y
  else if j = 4 then
    let z := r.add (((square omega).mul (x 4)).scale (-1))
    z.add ((omega.mul (x 6)).scale (-2))
  else r

def kinematics (j : ℕ) : Rect := (derivX j).add ((x (j+3)).scale (-1))

def distanceRow : Rect :=
  let r := ((deltaX 1 3).mul (deltaX 1 6)).add ((deltaX 1 4).mul (deltaX 1 7))
  let q := r.add ((x 0).mul ((deltaX 1 5).mul (deltaX 1 8)))
  (((cube (x 9)).mul q).add (derivX 9)).add (x 2)

def raw (j : Fin 10) : Rect :=
  if j.val < 3 then
    if j = 0 then firstAnchor else if j = 1 then meanAnchor else gammaAnchor
  else if j.val < 6 then force j.val
  else if j.val < 9 then kinematics (j.val-3)
  else distanceRow

def rawNumerator (j : Fin 10) : CExpr :=
  (raw j).align (raw j).k (raw j).n commonDenom

/-- Spatial padding never crosses a parameter row in these rectangles. -/
theorem raw_sizes : ∀ j : Fin 10, 2*(raw j).k < W ∧
    (raw j).n ≤ 120 ∧ (raw j).den ∣ commonDenom := by
  native_decide

def signHex (s : String) : ℤ :=
  if s.startsWith "-" then -(readHex (s.drop 1).toString : ℤ) else readHex s

def lines (s : String) : Array String := ((s.splitOn "\n").filter (· ≠ "")).toArray

def witnessExpr (a : Array (ℤ × ℤ)) : CExpr :=
  ⟨expressionTable (a.map Prod.fst), expressionTable (a.map Prod.snd)⟩

def agrees (e f : Expr) : Prop :=
  let q := e.add (constMul (-1) f)
  q.sizeBound < (2:ℤ)^bits ∧ q.packed bits = 0

instance (e f : Expr) : Decidable (agrees e f) := by unfold agrees; infer_instance

theorem agrees_sound {e f : Expr} (h : agrees e f) : e.poly = f.poly := by
  have hh := (e.add (constMul (-1) f)).zero_of_check bits h.1 h.2
  apply sub_eq_zero.mp
  simpa [constMul, Expr.poly, sub_eq_add_neg] using hh

def rowCheck (j : Fin 10) (data : Array (ℤ×ℤ)) : Prop :=
  let w := witnessExpr data
  agrees (rawNumerator j).re w.re ∧ agrees (rawNumerator j).im w.im

instance (j : Fin 10) (data : Array (ℤ×ℤ)) : Decidable (rowCheck j data) := by
  unfold rowCheck
  infer_instance

theorem rowCheck_sound {j : Fin 10} {data : Array (ℤ×ℤ)} (h : rowCheck j data) :
    let w := witnessExpr data
    (rawNumerator j).re.poly = w.re.poly ∧ (rawNumerator j).im.poly = w.im.poly :=
  ⟨agrees_sound h.1, agrees_sound h.2⟩

end RadiiPolynomial.Examples.Marchal.Internal.Residual
