import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CellCalculus
import LeanCert.Engine.ReflectiveSum
import Mathlib.Analysis.Real.Pi.Bounds

/-! Verified dyadic enclosures for the true periodic Whitham multiplier. -/

noncomputable section
open LeanCert.Core LeanCert.Engine

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

def prec : Int := -100

def point (q : ℚ) : IntervalDyadic := IntervalDyadic.ofIntervalRat (.singleton q) prec

theorem mem_point (q : ℚ) : (q : ℝ) ∈ point q :=
  IntervalDyadic.mem_ofIntervalRat (IntervalRat.mem_singleton q) prec (by decide)

def piBox : IntervalDyadic :=
  IntervalDyadic.ofIntervalRat ⟨3.14159265358979323846, 3.14159265358979323847, by norm_num⟩ prec

theorem mem_piBox : Real.pi ∈ piBox := by
  apply IntervalDyadic.mem_ofIntervalRat _ prec (by decide)
  constructor
  · exact_mod_cast Real.pi_gt_d20.le
  · exact_mod_cast Real.pi_lt_d20.le

def mulBox (I J : IntervalDyadic) : IntervalDyadic := I.mul J

theorem mem_mulBox {I J : IntervalDyadic} {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J) :
    x*y ∈ mulBox I J :=
  IntervalDyadic.mem_mul hx hy

private def trim (I : IntervalDyadic) := IntervalDyadic.ofIntervalRat I.toIntervalRat prec

private theorem mem_trim {x : ℝ} {I : IntervalDyadic} (hx : x ∈ I) : x ∈ trim I :=
  IntervalDyadic.mem_ofIntervalRat (IntervalDyadic.mem_toIntervalRat.mp hx) prec (by decide)

def squareIter : ℕ → IntervalDyadic → IntervalDyadic
  | 0, I => I
  | n+1, I => let J := squareIter n I; trim (mulBox J J)

theorem mem_squareIter {I : IntervalDyadic} {x : ℝ} (hx : x ∈ I) (n : ℕ) :
    x ^ (2^n : ℕ) ∈ squareIter n I := by
  induction n with
  | zero => simpa [squareIter] using hx
  | succ n ih =>
    rw [pow_succ (a := (2 : ℕ)), pow_mul, pow_two]
    exact mem_trim (mem_mulBox ih ih)

def expSmall (I : IntervalDyadic) : IntervalDyadic :=
  expIntervalDyadic I { precision := prec, taylorDepth := 32 }

theorem mem_expSmall {x : ℝ} {I : IntervalDyadic} (hx : x ∈ I) : Real.exp x ∈ expSmall I :=
  mem_expIntervalDyadic hx _ (by decide)

def expNegativeTwice (I : IntervalDyadic) : IntervalDyadic :=
  squareIter 7 (expSmall (mulBox (point (-1/64)) I))

theorem mem_expNegativeTwice {x : ℝ} {I : IntervalDyadic} (hx : x ∈ I) :
    Real.exp (-2*x) ∈ expNegativeTwice I := by
  have hc : (-1/64 : ℝ) ∈ point (-1/64) := by exact_mod_cast (mem_point (-1/64))
  have hh := mem_squareIter (mem_expSmall (mem_mulBox hc hx)) 7
  have he : Real.exp ((-1/64 : ℝ)*x) ^ (2^7 : ℕ) = Real.exp (-2*x) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    norm_num; ring
  exact he ▸ hh

def invBox (I : IntervalDyadic) : IntervalDyadic :=
  IntervalDyadic.ofIntervalRat (invInterval I.toIntervalRat) prec

theorem mem_invBox {x : ℝ} {I : IntervalDyadic} (hx : x ∈ I) (hlo : 0 < I.lo.toRat) :
    x⁻¹ ∈ invBox I :=
  IntervalDyadic.mem_ofIntervalRat (mem_invInterval_pos (IntervalDyadic.mem_toIntervalRat.mp hx) hlo)
    prec (by decide)

def divideBox (I J : IntervalDyadic) : IntervalDyadic := mulBox I (invBox J)

theorem mem_divideBox {x y : ℝ} {I J : IntervalDyadic} (hx : x ∈ I) (hy : y ∈ J)
    (hlo : 0 < J.lo.toRat) : x/y ∈ divideBox I J := by
  rw [div_eq_mul_inv]
  exact mem_mulBox hx (mem_invBox hy hlo)

def sqrtIntervalSharp (I : IntervalRat) : IntervalRat :=
  let L := max 0 I.lo
  let U := max 0 I.hi
  ⟨IntervalRat.sqrtRatLowerPrec L 90, IntervalRat.sqrtRatUpperPrec U 90, by
    have hl := IntervalRat.sqrtRatLowerPrec_le_sqrt (le_max_left (0 : ℚ) I.lo) 90
    have hu := IntervalRat.sqrt_le_sqrtRatUpperPrec (le_max_left (0 : ℚ) I.hi) 90
    have hm : (L : ℝ) ≤ (U : ℝ) := by
      exact_mod_cast (max_le_max_left (0 : ℚ) I.le)
    exact_mod_cast hl.trans ((Real.sqrt_le_sqrt hm).trans hu)⟩

theorem mem_sqrtIntervalSharp {x : ℝ} {I : IntervalRat} (hx : x ∈ I) :
    Real.sqrt x ∈ sqrtIntervalSharp I := by
  have hl := IntervalRat.sqrtRatLowerPrec_le_sqrt (le_max_left (0 : ℚ) I.lo) 90
  have hu := IntervalRat.sqrt_le_sqrtRatUpperPrec (le_max_left (0 : ℚ) I.hi) 90
  have he : Real.sqrt (max 0 x) = Real.sqrt x := by
    rcases le_total 0 x with hp|hn
    · rw [max_eq_right hp]
    · rw [max_eq_left hn, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos hn]
  have hLo : ((max 0 I.lo : ℚ) : ℝ) ≤ max 0 x := by
    push_cast
    exact max_le_max_left _ hx.1
  have hHi : max 0 x ≤ ((max 0 I.hi : ℚ) : ℝ) := by
    push_cast
    exact max_le_max_left _ hx.2
  refine ⟨hl.trans ?_, ?_⟩
  · simpa only [he] using Real.sqrt_le_sqrt hLo
  · rw [← he]
    exact (Real.sqrt_le_sqrt hHi).trans hu

def sqrtBox (I : IntervalDyadic) : IntervalDyadic :=
  IntervalDyadic.ofIntervalRat (sqrtIntervalSharp I.toIntervalRat) prec

theorem mem_sqrtBox {x : ℝ} {I : IntervalDyadic} (hx : x ∈ I) : Real.sqrt x ∈ sqrtBox I :=
  IntervalDyadic.mem_ofIntervalRat
    (mem_sqrtIntervalSharp (IntervalDyadic.mem_toIntervalRat.mp hx)) prec (by decide)

def freqBox (d i : ℕ) : IntervalDyadic := mulBox (point ((i : ℚ)/d)) piBox

theorem mem_freqBox (d i : ℕ) :
    cellFrequency (d : ℝ) (i : ℤ) ∈ freqBox d i := by
  have h : ((i : ℝ)/(d : ℝ)) ∈ point ((i : ℚ)/d) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using mem_point ((i : ℚ)/d)
  have h' := mem_mulBox h mem_piBox
  simpa [freqBox, cellFrequency, div_mul_eq_mul_div] using h'

def tanhDenominator (I : IntervalDyadic) : IntervalDyadic :=
  (point 1).add (expNegativeTwice I)

def tanhBox (I : IntervalDyadic) : IntervalDyadic :=
  divideBox ((point 1).sub (expNegativeTwice I)) (tanhDenominator I)

private theorem tanh_exp_neg (x : ℝ) :
    Real.tanh x = (1-Real.exp (-2*x))/(1+Real.exp (-2*x)) := by
  rw [Real.tanh_eq]
  have hp : 0 < Real.exp x + Real.exp (-x) := by positivity
  have hn : 0 < 1+Real.exp (-2*x) := by positivity
  rw [div_eq_div_iff hp.ne' hn.ne']
  have h₀ : Real.exp x * Real.exp (-2*x) = Real.exp (-x) := by rw [← Real.exp_add]; congr 1; ring
  simp only [mul_add, sub_mul, mul_one, one_mul]
  linear_combination 2*h₀

theorem mem_tanhBox {x : ℝ} {I : IntervalDyadic} (hx : x ∈ I)
    (hlo : 0 < (tanhDenominator I).lo.toRat) : Real.tanh x ∈ tanhBox I := by
  have he := mem_expNegativeTwice hx
  have h₁ : (1 : ℝ) ∈ point 1 := by exact_mod_cast (mem_point 1)
  rw [tanh_exp_neg]
  exact mem_divideBox (IntervalDyadic.mem_sub h₁ he) (IntervalDyadic.mem_add h₁ he) hlo

def dispersionBox (T : ℚ) (d i : ℕ) : IntervalDyadic :=
  if i = 0 then point 1 else
    let I := freqBox d i
    let Q := (point 1).add (mulBox (point T) (mulBox I I))
    sqrtBox (mulBox (divideBox (tanhBox I) I) Q)

theorem mem_dispersionBox (T : ℚ) {d i : ℕ} (hd : 0 < d)
    (hlo : i ≠ 0 → 0 < (freqBox d i).lo.toRat)
    (htanh : i ≠ 0 → 0 < (tanhDenominator (freqBox d i)).lo.toRat) :
    whithamSymbol T (cellFrequency (d : ℝ) i) ∈ dispersionBox T d i := by
  by_cases hi : i = 0
  · subst i
    simpa [whithamSymbol, cellFrequency, dispersionBox] using (show (1 : ℝ) ∈ point 1 by exact_mod_cast mem_point 1)
  · have hI := mem_freqBox d i
    have he : cellFrequency (d : ℝ) i ≠ 0 := by
      have hi' : (i : ℝ) ≠ 0 := by exact_mod_cast hi
      simpa only [cellFrequency, Int.cast_natCast] using
        div_ne_zero (mul_ne_zero hi' Real.pi_ne_zero) (by exact_mod_cast hd.ne')
    unfold whithamSymbol dispersionBox
    rw [ite_eq_right hi, ite_eq_right he]
    apply mem_sqrtBox
    have h₁ : (1 : ℝ) ∈ point 1 := by exact_mod_cast mem_point 1
    rw [pow_two]
    exact mem_mulBox (mem_divideBox (mem_tanhBox hI (htanh hi)) hI (hlo hi))
      (IntervalDyadic.mem_add h₁ (mem_mulBox (mem_point T) (mem_mulBox hI hI)))

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
