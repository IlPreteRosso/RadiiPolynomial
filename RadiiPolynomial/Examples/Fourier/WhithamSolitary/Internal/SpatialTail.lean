import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.KernelDecay
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Young
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Real-line periodization error from two exterior exponential tails. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization

def periodize (d : ℝ) (S : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' j : ℤ, S (x+(2*d)*(j : ℝ))

def periodError (d : ℝ) (S : ℝ → ℂ) (x : ℝ) : ℂ :=
  S x - (Ioo (-d) d).indicator (periodize d S) x

private theorem sum_geometric_norm_le {u : ℕ → ℂ} {q C : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (hb : ∀ n, ‖u n‖ ≤ C*q^n) :
    Summable u ∧ ‖∑' n, u n‖ ≤ C/(1-q) := by
  have hgeom := summable_geometric_of_lt_one hq hq'
  have hC : Summable (fun n : ℕ => C*q^n) := hgeom.mul_left _
  have hbu : Summable fun n => ‖u n‖ :=
    hC.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨hbu.of_norm, (norm_tsum_le_tsum_norm hbu).trans ?_⟩
  refine (hbu.tsum_le_tsum hb hC).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq', div_eq_mul_inv]

theorem summable_periodize_inside {a d Q : ℝ} (hd : 0 < d)
    (hgeo : Real.exp (-a*(2*d)) < 1) (S : ℝ → ℂ)
    (hR : ∀ x, d ≤ x → ‖S x‖ ≤ Q*Real.exp (-a*(x-d)))
    (hL : ∀ x, x ≤ -d → ‖S x‖ ≤ Q*Real.exp (-a*(-d-x)))
    {x : ℝ} (hx : x ∈ Ioo (-d) d) :
    Summable fun j : ℤ => S (x+(2*d)*(j : ℝ)) := by
  let q := Real.exp (-a*(2*d))
  have hq : 0 < q := Real.exp_pos _
  let u : ℤ → ℂ := fun j => S (x+(2*d)*(j : ℝ))
  have hP (n : ℕ) : ‖u ((n : ℤ)+1)‖ ≤ (Q*Real.exp (-a*(x+d)))*q^n := by
    have hp := hR (x+(2*d)*(n+1)) (by
      have hn : 0 ≤ (n : ℝ) := by positivity
      nlinarith [mul_nonneg hd.le hn, hx.1])
    have he : -a*(x+(2*d)*((n : ℝ)+1)-d) =
        -a*(x+d)+(n : ℝ)*(-a*(2*d)) := by ring
    rw [he, Real.exp_add, Real.exp_natCast_mul, ← mul_assoc] at hp
    simpa only [u, Int.cast_add, Int.cast_natCast, Int.cast_one, q] using hp
  have hN (n : ℕ) : ‖u (-((n : ℤ)+1))‖ ≤ (Q*Real.exp (-a*(d-x)))*q^n := by
    have hp := hL (x-(2*d)*(n+1)) (by
      have hn : 0 ≤ (n : ℝ) := by positivity
      nlinarith [mul_nonneg hd.le hn, hx.2])
    have he : -a*(-d-(x-(2*d)*((n : ℝ)+1))) =
        -a*(d-x)+(n : ℝ)*(-a*(2*d)) := by ring
    rw [he, Real.exp_add, Real.exp_natCast_mul, ← mul_assoc] at hp
    simpa only [u, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, mul_neg,
      ← sub_eq_add_neg, q] using hp
  obtain ⟨hp,_⟩ := sum_geometric_norm_le hq.le hgeo hP
  obtain ⟨hn,_⟩ := sum_geometric_norm_le hq.le hgeo hN
  exact Summable.of_add_one_of_neg_add_one hp hn

/-- The two ends of the cell are the only interfaces. Each bound refers to
ordinary, real-line values of the action \(S\). -/
theorem periodError_pointwise {a d Q : ℝ} (hd : 0 < d) (hQ : 0 ≤ Q)
    (hgeo : Real.exp (-a*(2*d)) ≤ 1/2)
    (S : ℝ → ℂ)
    (hR : ∀ x, d ≤ x → ‖S x‖ ≤ Q*Real.exp (-a*(x-d)))
    (hL : ∀ x, x ≤ -d → ‖S x‖ ≤ Q*Real.exp (-a*(-d-x))) (x : ℝ) :
    ‖periodError d S x‖ ≤ (Q/(1-Real.exp (-a*(2*d))))*(Real.exp (-a*|x+d|)+Real.exp (-a*|x-d|)) := by
  let q := Real.exp (-a*(2*d))
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := hgeo.trans_lt (by norm_num)
  by_cases hx : x ∈ Ioo (-d) d
  · let u : ℤ → ℂ := fun j => S (x+(2*d)*(j : ℝ))
    have hP (n : ℕ) : ‖u ((n : ℤ)+1)‖ ≤ (Q*Real.exp (-a*(x+d)))*q^n := by
      have hp := hR (x+(2*d)*(n+1)) (by
        have hn : 0 ≤ (n : ℝ) := by positivity
        nlinarith [mul_nonneg hd.le hn, hx.1])
      have he : -a*(x+(2*d)*((n : ℝ)+1)-d) =
          -a*(x+d)+(n : ℝ)*(-a*(2*d)) := by ring
      rw [he, Real.exp_add, Real.exp_natCast_mul, ← mul_assoc] at hp
      simpa only [u, Int.cast_add, Int.cast_natCast, Int.cast_one, q] using hp
    have hN (n : ℕ) : ‖u (-((n : ℤ)+1))‖ ≤ (Q*Real.exp (-a*(d-x)))*q^n := by
      have hp := hL (x-(2*d)*(n+1)) (by
        have hn : 0 ≤ (n : ℝ) := by positivity
        nlinarith [mul_nonneg hd.le hn, hx.2])
      have he : -a*(-d-(x-(2*d)*((n : ℝ)+1))) =
          -a*(d-x)+(n : ℝ)*(-a*(2*d)) := by ring
      rw [he, Real.exp_add, Real.exp_natCast_mul, ← mul_assoc] at hp
      simpa only [u, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, mul_neg,
        ← sub_eq_add_neg, q] using hp
    obtain ⟨hp,hp'⟩ := sum_geometric_norm_le hq.le hq' hP
    obtain ⟨hn,hn'⟩ := sum_geometric_norm_le hq.le hq' hN
    have he : periodize d S x = (∑' n : ℕ, u ((n : ℤ)+1)) + S x +
        (∑' n : ℕ, u (-((n : ℤ)+1))) := by
      unfold periodize
      simpa [u] using tsum_of_add_one_of_neg_add_one hp hn
    rw [periodError, indicator_of_mem hx, he]
    have he' : S x - ((∑' n : ℕ, u ((n : ℤ)+1)) + S x + (∑' n : ℕ, u (-((n : ℤ)+1)))) =
        -((∑' n : ℕ, u ((n : ℤ)+1))+(∑' n : ℕ, u (-((n : ℤ)+1)))) := by abel
    rw [he', norm_neg, abs_of_pos (by linarith [hx.1] : 0 < x+d), abs_of_neg (by linarith [hx.2] : x-d < 0),
      show -(x-d) = d-x by ring]
    refine (norm_add_le _ _).trans ((add_le_add hp' hn').trans_eq ?_)
    unfold q
    ring
  · rw [periodError, indicator_of_notMem hx, sub_zero]
    have he : d ≤ x ∨ x ≤ -d := by
      by_contra h
      push Not at h
      exact hx ⟨h.2,h.1⟩
    have hQ' : Q ≤ Q/(1-q) := by
      apply (le_div_iff₀ (sub_pos.2 hq')).2
      nlinarith [mul_nonneg hQ hq.le]
    rcases he with hx'|hx'
    · have h := hR x hx'
      have h' : |x-d| = x-d := abs_of_nonneg (sub_nonneg.2 hx')
      rw [← h'] at h
      have h₀ := Real.exp_nonneg (-a*|x+d|)
      have h₁ := Real.exp_nonneg (-a*|x-d|)
      change ‖S x‖ ≤ (Q/(1-q)) * (Real.exp (-a*|x+d|)+Real.exp (-a*|x-d|))
      have hp : 0 ≤ Q/(1-q) := hQ.trans hQ'
      nlinarith only [h, mul_le_mul_of_nonneg_right hQ' h₀,
        mul_le_mul_of_nonneg_right hQ' h₁, mul_nonneg hp h₀, mul_nonneg hp h₁]
    · have h := hL x hx'
      have h' : |x+d| = -d-x := by
        rw [abs_of_nonpos (by linarith)]
        ring
      rw [← h'] at h
      have h₀ := Real.exp_nonneg (-a*|x+d|)
      have h₁ := Real.exp_nonneg (-a*|x-d|)
      change ‖S x‖ ≤ (Q/(1-q)) * (Real.exp (-a*|x+d|)+Real.exp (-a*|x-d|))
      have hp : 0 ≤ Q/(1-q) := hQ.trans hQ'
      nlinarith only [h, mul_le_mul_of_nonneg_right hQ' h₀,
        mul_le_mul_of_nonneg_right hQ' h₁, mul_nonneg hp h₀, mul_nonneg hp h₁]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
