import Mathlib.Data.Nat.Sqrt
import RadiiPolynomial.Examples.Parameterization.KawaharaSoliton.Arithmetic

/-!
# An even solitary wave of the Kawahara equation: the finite data and the finite checks

Rational data and computable definitions; no statement about real numbers is made in this file.

* The exponents: balls for the characteristic root `mu(nu)` in the open first quadrant at the two
  ends of the interval `[nuL, nuH]` and on the whole interval, and the ball `lamB` of `mu(0)`.
* The tables: a ball for each coefficient of degree at most `truncationDegree`, of the wave (`TA`)
  and of the eigenfunction (`TLo`, `THi`, `TW`). They are computed here, not read from a file.
* The sums at `x = 0` of the series and of the secants of the shooting map.
* `checkList`: the 24 rational checks of the proof.
-/

namespace RadiiPolynomial.Examples.Parameterization.KawaharaSoliton

open ComplexBall

/-! ### The exponents -/

/-- The value of the coefficient `lam1`, as a literal for the computation. -/
def l1 : ℚ := 1 / 12

/-- The value of the coefficient `lam2`, as a literal for the computation. -/
def l2 : ℚ := 239 / 2880

/-- The real part `l1 / (2 l2)` of `mu^2`. -/
def X0 : ℚ := 120 / 239

/-- A rational number just below the square root. It is not used as a bound without a check. -/
private def sqLo (q : ℚ) : ℚ := (Nat.sqrt (⌊q * 4 ^ 64⌋).toNat : ℚ) / 2 ^ 64

/-- A rational number just above the square root. It is not used as a bound without a check. -/
private def sqHi (q : ℚ) : ℚ := sqLo q + 2 / 2 ^ 64

/-- Rational bounds of the modulus of `mu^2`, of `Re mu` and of `Im mu`. -/
structure MuC where
  /-- The lower bound of `|mu^2|`. -/
  Ml : ℚ
  /-- The upper bound of `|mu^2|`. -/
  Mh : ℚ
  /-- The lower bound of `Re mu`. -/
  rl : ℚ
  /-- The upper bound of `Re mu`. -/
  rh : ℚ
  /-- The lower bound of `Im mu`. -/
  sl : ℚ
  /-- The upper bound of `Im mu`. -/
  sh : ℚ

/-- Proposed bounds for `mu(nu)`, `nl ≤ nu ≤ nh`; they are checked by `MuC.ok`. -/
private def mkMu (nl nh : ℚ) : MuC :=
  let Ml := sqLo ((1 - nh) / l2)
  let Mh := sqHi ((1 - nl) / l2)
  ⟨Ml, Mh, sqLo ((Ml + X0) / 2), sqHi ((Mh + X0) / 2), sqLo ((Ml - X0) / 2), sqHi ((Mh - X0) / 2)⟩

/-- The square certificates for `mu(nu)`, `nl ≤ nu ≤ nh`. -/
def MuC.ok (c : MuC) (nl nh : ℚ) : Bool :=
  decide (0 ≤ c.Ml) && decide (0 ≤ c.Mh) && decide (0 ≤ c.rl) && decide (0 ≤ c.rh) &&
  decide (0 ≤ c.sl) && decide (0 ≤ c.sh) &&
  decide (c.Ml ^ 2 ≤ (1 - nh) / l2) && decide ((1 - nl) / l2 ≤ c.Mh ^ 2) &&
  decide (c.rl ^ 2 ≤ (c.Ml + X0) / 2) && decide ((c.Mh + X0) / 2 ≤ c.rh ^ 2) &&
  decide (c.sl ^ 2 ≤ (c.Ml - X0) / 2) && decide ((c.Mh - X0) / 2 ≤ c.sh ^ 2)

/-- The ball around the rectangle of the bounds of `Re mu` and `Im mu`. -/
def MuC.ball (c : MuC) : ComplexBall :=
  ⟨(c.rl + c.rh) / 2, (c.sl + c.sh) / 2, (c.rh - c.rl) / 2 + (c.sh - c.sl) / 2⟩

/-- The left end of the interval for `nu`. -/
def nuL : ℚ := -1.146218

/-- The right end of the interval for `nu`. -/
def nuH : ℚ := -1.144218

/-- Bounds for `mu(0)`. -/
def muLam : MuC := mkMu 0 0

/-- Bounds for `mu(nuL)`. -/
def muLo : MuC := mkMu nuL nuL

/-- Bounds for `mu(nuH)`. -/
def muHi : MuC := mkMu nuH nuH

/-- Bounds for `mu(nu)` on the whole interval. -/
def muWide : MuC := mkMu nuL nuH

/-- The ball of `lambda = mu(0)`, the decay exponent of the wave. -/
def lamB : ComplexBall := muLam.ball

/-- The ball of `mu + m lambda + n conj lambda`. -/
def zB (M : ComplexBall) (m n : ℕ) : ComplexBall := add M (add (smul m lamB) (smul n lamB.conj))

/-- The ball of `1 - nu - z^2/12 + 239/2880 z^4`. -/
def QB (nB M : ComplexBall) (m n : ℕ) : ComplexBall :=
  let w := mul (zB M m n) (zB M m n)
  add (add (ofQ 1) (smul (-1) nB)) (add (smul (-l1) w) (smul l2 (mul w w)))

/-! ### Tables of coefficients -/

/-- The degree up to which the coefficients are enclosed one by one. -/
def truncationDegree : ℕ := 20

/-- The constant of the majorant `majorantConstant * majorantRatio ^ (m + n)`. -/
def majorantConstant : ℚ := 20

/-- The ratio of the majorant `majorantConstant * majorantRatio ^ (m + n)`. -/
def majorantRatio : ℚ := 46 / 100

/-- A table of balls: the row of degree `d` has the entries `(m, d - m)`, `0 ≤ m ≤ d`. -/
abbrev Tab := Array (Array ComplexBall)

/-- The entry `(m, n)` of a table, `0` outside. -/
def look (T : Tab) (m n : ℕ) : ComplexBall := (T.getD (m + n) #[]).getD m (ofQ 0)

/-- Guarded convolution; `lin = false` leaves out both ends, `lin = true` only the first. -/
def gB (lin : Bool) (F G : ℕ → ℕ → ComplexBall) (m n : ℕ) : ComplexBall :=
  sum (fun i => sum (fun j => if i + j = 0 ∨ (lin = false ∧ i + j = m + n) then ofQ 0
    else mul (F i j) (G (m - i) (n - j))) (n + 1)) (m + 1)

/-- The solution of `P x = - k S`, proposed with a radius; it is checked afterwards. -/
private def solveB (k : ℚ) (S P : ComplexBall) : ComplexBall :=
  let d := P.re ^ 2 + P.im ^ 2
  let a := rnd (-k * (S.re * P.re + S.im * P.im) / d)
  let b := rnd (-k * (S.im * P.re - S.re * P.im) / d)
  let e := (add (smul k S) (mul ⟨a, b, 0⟩ P)).mag
  ⟨a, b, rnd (e / P.low) + 2 / scale⟩

/-- The check that every solution of `P x = - k S` lies in `t`. -/
def stepOk (k : ℚ) (S P t : ComplexBall) : Bool :=
  decide (0 < P.low) && decide ((add (smul k S) (mul ⟨t.re, t.im, 0⟩ P)).mag ≤ t.r * P.low)

/-- The table of the wave, degree by degree: `0` at degree 0, `1` at degree 1, then the solution of
the recursion. -/
private def buildA : Tab :=
  (List.range (truncationDegree + 1)).foldl (fun T d => T.push (((List.range (d + 1)).map fun m =>
    if d = 0 then ofQ 0 else if d = 1 then ofQ 1 else
      solveB (15 / 2) (gB false (look T) (look T) m (d - m))
        (QB (ofQ 0) (ofQ 0) m (d - m))).toArray)) #[]

/-- The table of the wave. -/
def tabA : Tab := buildA

/-- The balls of the coefficients of the wave. -/
def TA : ℕ → ℕ → ComplexBall := look tabA

/-- The table of the eigenfunction for `nu` in `nB` and `mu(nu)` in `M`, degree by degree: `1` at
degree 0, then the solution of the recursion. -/
private def buildC (nB M : ComplexBall) : Tab :=
  (List.range (truncationDegree + 1)).foldl (fun T d => T.push (((List.range (d + 1)).map fun m =>
    if d = 0 then ofQ 1 else
      solveB 15 (gB true TA (look T) m (d - m)) (QB nB M m (d - m))).toArray)) #[]

/-- The ball around the interval for `nu`. -/
def nuBWide : ComplexBall := ⟨(nuL + nuH) / 2, 0, (nuH - nuL) / 2⟩

/-- The table of the eigenfunction at `nuL`. -/
def tabLo : Tab := buildC (ofQ nuL) muLo.ball

/-- The table of the eigenfunction at `nuH`. -/
def tabHi : Tab := buildC (ofQ nuH) muHi.ball

/-- The table of the eigenfunction on the whole interval. -/
def tabWide : Tab := buildC nuBWide muWide.ball

/-- The balls of the coefficients of the eigenfunction at `nuL`. -/
def TLo : ℕ → ℕ → ComplexBall := look tabLo

/-- The balls of the coefficients of the eigenfunction at `nuH`. -/
def THi : ℕ → ℕ → ComplexBall := look tabHi

/-- The balls of the coefficients of the eigenfunction on the whole interval. -/
def TW : ℕ → ℕ → ComplexBall := look tabWide

/-- A check at all index pairs of degree at most `truncationDegree`. -/
def allDeg (p : ℕ → ℕ → Bool) : Bool :=
  (List.range (truncationDegree + 1)).all fun m => (List.range (truncationDegree + 1)).all fun n =>
    if m + n ≤ truncationDegree then p m n else true

/-- The check of a table of the wave: the data of degree at most 1, the recursion and the majorant
at every other entry. -/
def checkA (T : ℕ → ℕ → ComplexBall) : Bool := allDeg fun m n =>
  if m + n = 0 then decide ((T m n).re = 0 ∧ (T m n).im = 0 ∧ (T m n).r = 0)
  else if m + n = 1 then decide ((T m n).re = 1 ∧ (T m n).im = 0 ∧ (T m n).r = 0)
  else stepOk (15 / 2) (gB false T T m n) (QB (ofQ 0) (ofQ 0) m n) (T m n) &&
    decide ((T m n).mag ≤ majorantConstant * majorantRatio ^ (m + n))

/-- The check of a table of the eigenfunction for `nu` in `nB` and `mu(nu)` in `M`: the datum of
degree 0, the recursion with the wave in `F` and the majorant at every other entry. -/
def checkC (nB M : ComplexBall) (F T : ℕ → ℕ → ComplexBall) : Bool := allDeg fun m n =>
  if m + n = 0 then decide ((T m n).re = 1 ∧ (T m n).im = 0 ∧ (T m n).r = 0)
  else stepOk 15 (gB true F T m n) (QB nB M m n) (T m n) &&
    decide ((T m n).mag ≤ majorantConstant * majorantRatio ^ (m + n))

/-! ### Sums at `x = 0` -/

/-- The bound of the part of every series beyond degree `truncationDegree`. -/
def tailE : ℚ := 1 / 10 ^ 8

/-- The ball of a double series: the sum of the balls of degree at most `truncationDegree`, widened
by `tailE`. -/
def headB (f : ℕ → ℕ → ComplexBall) : ComplexBall :=
  (sum (fun m => sum (fun n => if m + n ≤ truncationDegree then f m n else ofQ 0)
    (truncationDegree + 1)) (truncationDegree + 1)).widen tailE

/-- The ball of `∑ (m or 1) g z^k s^m conj(s)^n`. -/
def obsB (wt : Bool) (G : ℕ → ℕ → ComplexBall) (M : ComplexBall) (k : ℕ) (s : ComplexBall) :
    ComplexBall := headB fun m n =>
  smul (if wt then m else 1) (mul (mul (G m n) ((zB M m n).pow k)) (mul (s.pow m) (s.conj.pow n)))

/-- The ball of `∑_{j < m} s^j t^(m-1-j)`. -/
def gsB (s t : ComplexBall) (m : ℕ) : ComplexBall :=
  sum (fun j => mul (s.pow j) (t.pow (m - 1 - j))) m

/-- The ball of the secant coefficient in `s` of the `k`-th sum at `x = 0`. -/
def sec1B (G : ℕ → ℕ → ComplexBall) (k : ℕ) (s : ComplexBall) : ComplexBall := headB fun m n =>
  mul (mul (G m n) ((zB (ofQ 0) m n).pow k)) (mul (gsB s s m) (s.conj.pow n))

/-- The ball of the secant coefficient in `conj s` of the `k`-th sum at `x = 0`. -/
def sec2B (G : ℕ → ℕ → ComplexBall) (k : ℕ) (s : ComplexBall) : ComplexBall := headB fun m n =>
  mul (mul (G m n) ((zB (ofQ 0) m n).pow k)) (mul (s.pow m) (gsB s.conj s.conj n))

/-- The centre of the ball for the manifold parameter `sigma`. -/
def s0 : ComplexBall := ⟨0.013966146280, -0.223891096320, 0⟩

/-- The radius of the ball for the manifold parameter `sigma`. -/
def del : ℚ := 1 / 10 ^ 6

/-- The ball for the manifold parameter `sigma`. -/
def sB : ComplexBall := ⟨s0.re, s0.im, del⟩

/-- The coefficient of the first derivative at 0 in the approximate inverse of the shooting map. -/
def A1 : ComplexBall := ⟨1.02151474153, -0.94719427875, 0⟩

/-- The coefficient of the third derivative at 0 in the approximate inverse of the shooting map. -/
def A2 : ComplexBall := ⟨-0.16191205729, 0.19561450473, 0⟩

/-- The preconditioned residual at `s0`. -/
def resB : ComplexBall :=
  add (mul A1 (obsB false TA (ofQ 0) 1 s0)) (mul A2 (obsB false TA (ofQ 0) 3 s0))

/-- The preconditioned secant coefficient in `s` on the ball `sB`. -/
def d1B : ComplexBall := add (mul A1 (sec1B TA 1 sB)) (mul A2 (sec1B TA 3 sB))

/-- The preconditioned secant coefficient in `conj s` on the ball `sB`. -/
def d2B : ComplexBall := add (mul A1 (sec2B TA 1 sB)) (mul A2 (sec2B TA 3 sB))

/-! ### The list of checks -/

/-- The 24 finite checks of the proof, numbered from 0: the characteristic roots (0 to 3), the
tables (4 to 7), the residual and the contraction of the shooting map (8, 9), the size of `s0` (10),
the independence of the two rows of the approximate inverse (11), the data of the solution used for
the kernel (12, 13), the second derivative of the wave at 0 (14), the signs at the two ends of the
interval for `nu` (15, 16) and on the whole interval (17), and the size of the exponents (18 to
23). -/
def checkList : List Bool :=
  [muLam.ok 0 0, muLo.ok nuL nuL, muHi.ok nuH nuH, muWide.ok nuL nuH, checkA TA,
    checkC (ofQ nuL) muLo.ball TA TLo, checkC (ofQ nuH) muHi.ball TA THi,
    checkC nuBWide muWide.ball TA TW,
    decide (resB.mag ≤ del / 2), decide ((add (ofQ (-1)) d1B).mag + d2B.mag ≤ 1 / 2),
    decide (s0.re ^ 2 + s0.im ^ 2 ≤ (22433 / 100000) ^ 2), imNeg A1 A2,
    imPos (obsB true TA (ofQ 0) 1 sB) (obsB true TA (ofQ 0) 3 sB),
    decide (0 < (obsB true TA (ofQ 0) 0 sB).low), decide (0 < (obsB false TA (ofQ 0) 2 sB).low),
    imNeg (obsB false TLo muLo.ball 1 sB) (obsB false TLo muLo.ball 3 sB),
    imPos (obsB false THi muHi.ball 1 sB) (obsB false THi muHi.ball 3 sB),
    imNeg (obsB false TW muWide.ball 0 sB) (obsB false TW muWide.ball 1 sB),
    decide (lamB.re - lamB.r ≥ 14 / 10),
    decide (lamB.re ^ 2 + lamB.im ^ 2 ≤ (189 / 100) ^ 2), decide (lamB.r ≤ 1 / 100),
    decide (muWide.ball.re ^ 2 + muWide.ball.im ^ 2 ≤ (228 / 100) ^ 2),
    decide (muWide.ball.r ≤ 1 / 100), decide (muWide.ball.re - muWide.ball.r ≥ 1)]

end RadiiPolynomial.Examples.Parameterization.KawaharaSoliton
