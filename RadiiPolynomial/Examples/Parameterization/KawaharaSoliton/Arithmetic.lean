import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# An even solitary wave of the Kawahara equation: complex balls with rational data

`ComplexBall` is a rational centre `re + i im` with a rational radius `r`. The first part has the
computable operations; `clean` rounds the data to multiples of `2^(-64)` and enlarges the radius.
The second part proves that each operation encloses the operation on complex numbers (`Mem`), and
that two signs read from the balls (`imPos`, `imNeg`) are signs of complex numbers.
-/

namespace RadiiPolynomial.Examples.Parameterization.KawaharaSoliton

/-- A complex ball: rational centre `re + i im`, rational radius `r`. -/
structure ComplexBall where
  /-- The real part of the centre. -/
  re : ℚ
  /-- The imaginary part of the centre. -/
  im : ℚ
  /-- The radius. -/
  r : ℚ

namespace ComplexBall

/-! ### Computable operations -/

/-- The denominator of rounded numbers. -/
def scale : ℚ := 2 ^ 64

/-- A rational number rounded down to a multiple of `1 / scale`. -/
def rnd (q : ℚ) : ℚ := (⌊q * scale⌋ : ℚ) / scale

/-- A ball with rounded data that contains the given ball. -/
def clean (B : ComplexBall) : ComplexBall := ⟨rnd B.re, rnd B.im, rnd B.r + 3 / scale⟩

/-- An upper bound of the modulus of the centre. -/
private def mag1 (B : ComplexBall) : ℚ := |B.re| + |B.im|

/-- An upper bound of the modulus on the ball. -/
def mag (B : ComplexBall) : ℚ := B.mag1 + B.r

/-- A lower bound of the modulus on the ball. -/
def low (B : ComplexBall) : ℚ := max |B.re| |B.im| - B.r

/-- The ball of radius 0 at a rational number. -/
def ofQ (q : ℚ) : ComplexBall := ⟨q, 0, 0⟩

/-- The ball of a sum. -/
def add (B C : ComplexBall) : ComplexBall := ⟨B.re + C.re, B.im + C.im, B.r + C.r⟩

/-- The ball of a rational multiple. -/
def smul (q : ℚ) (B : ComplexBall) : ComplexBall := ⟨q * B.re, q * B.im, |q| * B.r⟩

/-- The ball of the complex conjugate. -/
def conj (B : ComplexBall) : ComplexBall := ⟨B.re, -B.im, B.r⟩

/-- The ball of a product, with rounded data. -/
def mul (B C : ComplexBall) : ComplexBall :=
  clean ⟨B.re * C.re - B.im * C.im, B.re * C.im + B.im * C.re,
    B.mag1 * C.r + B.r * C.mag1 + B.r * C.r⟩

/-- The ball with its radius enlarged by `e`. -/
def widen (B : ComplexBall) (e : ℚ) : ComplexBall := ⟨B.re, B.im, B.r + e⟩

/-- The ball of a power. -/
def pow (B : ComplexBall) : ℕ → ComplexBall
  | 0 => ofQ 1
  | n + 1 => mul (pow B n) B

/-- The ball of the sum of the first terms of a sequence. -/
def sum (f : ℕ → ComplexBall) : ℕ → ComplexBall
  | 0 => ofQ 0
  | n + 1 => add (sum f n) (f n)

/-- The check that `Im (z conj w) > 0` on the two balls. -/
def imPos (z w : ComplexBall) : Bool := let p := mul z w.conj; decide (0 < p.im - p.r)

/-- The check that `Im (z conj w) < 0` on the two balls. -/
def imNeg (z w : ComplexBall) : Bool := let p := mul z w.conj; decide (p.im + p.r < 0)

/-! ### Soundness -/

open Finset ComplexConjugate

/-- The centre as a complex number. -/
def centre (B : ComplexBall) : ℂ := ⟨(B.re : ℝ), (B.im : ℝ)⟩

/-- Membership in the ball. -/
def Mem (z : ℂ) (B : ComplexBall) : Prop := ‖z - B.centre‖ ≤ (B.r : ℝ)

variable {z w : ℂ} {B C : ComplexBall}

private theorem norm_centre_le (B : ComplexBall) : ‖B.centre‖ ≤ (B.mag1 : ℝ) := by
  simpa [mag1, centre] using Complex.norm_le_abs_re_add_abs_im B.centre

private theorem Mem.r_nonneg (h : Mem z B) : (0 : ℝ) ≤ B.r := (norm_nonneg _).trans h

theorem Mem.norm_le (h : Mem z B) : ‖z‖ ≤ (B.mag : ℝ) := by
  have h1 := norm_le_norm_add_norm_sub' z B.centre
  have h2 := norm_centre_le B
  unfold Mem at h
  push_cast [mag]
  linarith

theorem Mem.low_le (h : Mem z B) : (B.low : ℝ) ≤ ‖z‖ := by
  have h1 := norm_le_norm_add_norm_sub' B.centre z
  rw [norm_sub_rev] at h1
  have h2 : max |(B.re : ℝ)| |(B.im : ℝ)| ≤ ‖B.centre‖ :=
    max_le (Complex.abs_re_le_norm B.centre) (Complex.abs_im_le_norm B.centre)
  unfold Mem at h
  push_cast [low]
  linarith

theorem Mem.ne_zero (h : Mem z B) (hl : 0 < B.low) : z ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le (by exact_mod_cast hl) h.low_le)

private theorem scale_pos : (0 : ℚ) < scale := by norm_num [scale]

private theorem abs_sub_rnd (q : ℚ) : |q - rnd q| ≤ 1 / scale := by
  have h1 := Int.floor_le (q * scale)
  have h2 := Int.lt_floor_add_one (q * scale)
  have hs := scale_pos
  have h3 : q - rnd q = (q * scale - ⌊q * scale⌋) / scale := by
    unfold rnd; field_simp
  rw [h3, abs_div, abs_of_pos hs]
  gcongr
  rw [abs_le]; constructor <;> linarith

private theorem Mem.clean (h : Mem z B) : Mem z B.clean := by
  have h1 : |(B.re : ℝ) - rnd B.re| ≤ 1 / scale := by exact_mod_cast abs_sub_rnd B.re
  have h2 : |(B.im : ℝ) - rnd B.im| ≤ 1 / scale := by exact_mod_cast abs_sub_rnd B.im
  have h3 : |(B.r : ℝ) - rnd B.r| ≤ 1 / scale := by exact_mod_cast abs_sub_rnd B.r
  have h4 := Complex.norm_le_abs_re_add_abs_im (B.centre - B.clean.centre)
  have h5 := norm_sub_le_norm_sub_add_norm_sub z B.centre B.clean.centre
  simp only [Complex.sub_re, Complex.sub_im, centre, ComplexBall.clean] at h4
  have h6 := (abs_le.1 h3).2
  unfold Mem at h ⊢
  have h7 : ((B.clean.r : ℚ) : ℝ) = rnd B.r + 3 * (1 / scale) := by
    simp only [ComplexBall.clean]; push_cast; ring
  rw [h7]
  simp only [centre, ComplexBall.clean] at h5 h ⊢
  linarith

theorem mem_ofQ (q : ℚ) : Mem (q : ℂ) (ofQ q) := by
  have : (ofQ q).centre = (q : ℂ) := Complex.ext (by simp [centre, ofQ]) (by simp [centre, ofQ])
  rw [Mem, this]; simp [ofQ]

theorem Mem.add (h : Mem z B) (h' : Mem w C) : Mem (z + w) (B.add C) := by
  have : (B.add C).centre = B.centre + C.centre :=
    Complex.ext (by simp [centre, ComplexBall.add]) (by simp [centre, ComplexBall.add])
  unfold Mem at *
  rw [this, add_sub_add_comm]
  refine (norm_add_le _ _).trans ?_
  push_cast [ComplexBall.add]
  linarith

theorem Mem.smul (q : ℚ) (h : Mem z B) : Mem ((q : ℂ) * z) (B.smul q) := by
  have : (B.smul q).centre = (q : ℂ) * B.centre :=
    Complex.ext (by simp [centre, ComplexBall.smul]) (by simp [centre, ComplexBall.smul])
  unfold Mem at *
  rw [this, ← mul_sub, norm_mul]
  push_cast [ComplexBall.smul]
  have : ‖(q : ℂ)‖ = |(q : ℝ)| := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rw [this]
  gcongr

theorem Mem.conj (h : Mem z B) : Mem (conj z) B.conj := by
  have : B.conj.centre = (starRingEnd ℂ) B.centre :=
    Complex.ext (by simp [centre, ComplexBall.conj]) (by simp [centre, ComplexBall.conj])
  unfold Mem at *
  rw [this, ← map_sub, RCLike.norm_conj]
  exact h

theorem Mem.mul (h : Mem z B) (h' : Mem w C) : Mem (z * w) (B.mul C) := by
  apply Mem.clean
  have e : (⟨((B.re * C.re - B.im * C.im : ℚ) : ℝ), ((B.re * C.im + B.im * C.re : ℚ) : ℝ)⟩ : ℂ)
      = B.centre * C.centre := Complex.ext (by simp [centre]) (by simp [centre])
  have hb := norm_centre_le B
  have hc := norm_centre_le C
  have m1 := (norm_nonneg _).trans hb
  have r1 := h.r_nonneg
  have r2 := h'.r_nonneg
  unfold Mem at *
  simp only [centre] at e ⊢
  rw [e]
  have : z * w - B.centre * C.centre
      = B.centre * (w - C.centre) + (z - B.centre) * C.centre
        + (z - B.centre) * (w - C.centre) := by ring
  simp only [centre] at this ⊢ h h' hb hc
  rw [this]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, norm_mul]
  push_cast
  gcongr

theorem Mem.widen {e : ℚ} (h : Mem z B) (h' : ‖w - z‖ ≤ (e : ℝ)) : Mem w (B.widen e) := by
  have := norm_sub_le_norm_sub_add_norm_sub w z B.centre
  unfold Mem at *
  show ‖w - B.centre‖ ≤ ((B.r + e : ℚ) : ℝ)
  push_cast
  linarith

theorem Mem.pow (h : Mem z B) (n : ℕ) : Mem (z ^ n) (B.pow n) := by
  induction n with
  | zero =>
    have h1 := mem_ofQ 1
    rw [Rat.cast_one] at h1
    rw [pow_zero]; exact h1
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem mem_zero : Mem 0 (ofQ 0) := by simpa using mem_ofQ 0

theorem mem_sum {f : ℕ → ℂ} {F : ℕ → ComplexBall} {n : ℕ} (h : ∀ i < n, Mem (f i) (F i)) :
    Mem (∑ i ∈ range n, f i) (sum F n) := by
  induction n with
  | zero => rw [sum_range_zero]; exact mem_zero
  | succ n ih =>
    rw [sum_range_succ]
    exact (ih fun i hi => h i (by omega)).add (h n (by omega))

theorem mem_point (B : ComplexBall) : Mem B.centre ⟨B.re, B.im, 0⟩ := by simp [Mem, centre]

theorem im_pos_of_imPos (h : Mem z B) (h' : Mem w C) (hp : imPos B C = true) :
    0 < (z * conj w).im := by
  have h1 := h.mul h'.conj
  have h2 := (Complex.abs_im_le_norm _).trans h1
  have h3 : (0 : ℝ) < (B.mul C.conj).im - (B.mul C.conj).r := by
    exact_mod_cast (by simpa [imPos] using hp : 0 < (B.mul C.conj).im - (B.mul C.conj).r)
  have h4 := (abs_le.1 h2).1
  simp only [Complex.sub_im, centre] at h4
  linarith

theorem im_neg_of_imNeg (h : Mem z B) (h' : Mem w C) (hp : imNeg B C = true) :
    (z * conj w).im < 0 := by
  have h1 := h.mul h'.conj
  have h2 := (Complex.abs_im_le_norm _).trans h1
  have h3 : ((B.mul C.conj).im : ℝ) + (B.mul C.conj).r < 0 := by
    exact_mod_cast (by simpa [imNeg] using hp : (B.mul C.conj).im + (B.mul C.conj).r < 0)
  have h4 := (abs_le.1 h2).2
  simp only [Complex.sub_im, centre] at h4
  linarith

end ComplexBall

end RadiiPolynomial.Examples.Parameterization.KawaharaSoliton
