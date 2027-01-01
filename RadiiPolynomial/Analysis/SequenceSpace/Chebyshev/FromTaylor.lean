import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.OneSided
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Separation
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Evaluation

/-!
# From Taylor coefficients to one-sided Chebyshev storage

At the endpoint x = (ρ + ρ⁻¹)/2 the Chebyshev recurrence has positive prices
Tₖ(x) = (ρ^k + ρ⁻ᵏ)/2. Expanding tⁿ Tₖ(t) by averaging adjacent modes
gives the column bound xⁿ Tₖ(x). In particular the Taylor weight s ≥ x
gives a map of operator norm at most one.
Conversely evaluation at x detects the price of each monomial, even if
the conversion is only required to agree on the real unit interval.

The target evaluator reads the constant once and every positive mode twice.
The linear map sets the negative slots to zero. It does not preserve the raw
bilateral convolution product. For example, the image of t has just 1/2 in slot 1.
Its convolution square reads as T₂/2, missing the constant 1/2 in t².
Mirror the stored coefficients before multiplying. In contrast, the affine
substitution and the Legendre algebra map in CrossGeometry use symmetric
Laurent series directly.
-/

noncomputable section

namespace RadiiPolynomial.l1Weighted

open Polynomial Polynomial.Chebyshev l1Chebyshev

variable {s ρ : PosReal}

private def endpoint (ρ : PosReal) : ℝ := ((ρ : ℝ) + (ρ : ℝ)⁻¹) / 2

private theorem endpoint_eq (ρ : PosReal) : endpoint ρ = Real.cosh (Real.log ρ) := by
  rw [endpoint, Real.cosh_eq, Real.exp_neg, Real.exp_log ρ.coe_pos]

/-- The Taylor series converges on the full real interval at every admissible weight. -/
theorem one_le_of_chebyshev_weight
    (h : ((ρ : ℝ) + (ρ : ℝ)⁻¹) / 2 ≤ (s : ℝ)) : 1 ≤ (s : ℝ) :=
  (Real.one_le_cosh (Real.log ρ)).trans ((endpoint_eq ρ).symm.trans_le h)

private theorem mode_price (ρ : PosReal) (n : ℕ) :
    2 * (T ℝ (n : ℤ)).eval (endpoint ρ) = (ρ : ℝ)^n + ((ρ : ℝ)⁻¹)^n := by
  rw [endpoint_eq, T_real_cosh, Int.cast_natCast, Real.cosh_eq, Real.exp_neg,
    Real.exp_natCast_mul, Real.exp_log ρ.coe_pos, inv_pow]
  ring

private def halfStore (n : ℕ) : ℝ := if n = 0 then 1 else 1 / 2

private theorem atom_eval (ρ : PosReal) (n : ℕ) (t : ℝ) :
    l1Chebyshev.eval (l1Chebyshev.single (ν := ρ) n (halfStore n)) t =
      (T ℝ n).eval t := by
  rw [l1Chebyshev.eval, toSeq_single]
  have h (k : ℕ) : (k : ℤ) + 1 ≠ 0 := by omega
  cases n with
  | zero => simp [toSeq_single, halfStore, h]
  | succ n =>
    rw [tsum_eq_single n]
    · simp [toSeq_single, halfStore, Ne.symm (h n)]
    · intro k hk
      simp [toSeq_single, hk]

variable [Fact (1 ≤ (ρ : ℝ))]

-- The only extra point needed beyond the physical interval is the endpoint itself.
private theorem endpoint_term (a : l1Chebyshev ρ) (n : ℕ) :
    ‖a.toSeq (n : ℤ) * (T ℝ n).eval (endpoint ρ)‖ ≤ ‖a (n : ℤ)‖ := by
  rw [norm_fiber_natCast, Real.norm_eq_abs, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hρ : 1 ≤ (ρ : ℝ) := Fact.out
  have hi := (inv_le_one_of_one_le₀ hρ).trans hρ
  have hp := pow_le_pow_left₀ (inv_nonneg.mpr ρ.coe_pos.le) hi n
  rw [abs_le]
  constructor <;> linarith [mode_price ρ n, pow_nonneg ρ.coe_pos.le n,
    pow_nonneg (inv_nonneg.mpr ρ.coe_pos.le) n]

private theorem endpoint_summable (a : l1Chebyshev ρ) :
    Summable (fun k : ℕ => a.toSeq ((k + 1 : ℕ) : ℤ) *
      (T ℝ ((k + 1 : ℕ) : ℤ)).eval (endpoint ρ)) :=
  Summable.of_norm_bounded ((summable_norm_natCast a).comp_injective (add_left_injective 1))
    (fun k => endpoint_term a (k + 1))

private theorem read_add (a b : l1Chebyshev ρ) {t : ℝ} (ht : |t| ≤ 1 ∨ t = endpoint ρ) :
    (a + b).eval t = a.eval t + b.eval t := by
  rcases ht with ht | rfl
  · exact l1Chebyshev.eval_add a b ht
  simp only [l1Chebyshev.eval, toSeq_add, add_mul]
  rw [(endpoint_summable a).tsum_add (endpoint_summable b)]
  ring

-- The auxiliary mode k lets the induction multiply by t using only the pair formula.
private theorem column (ρ : PosReal) [Fact (1 ≤ (ρ : ℝ))] (n : ℕ) (k : ℤ) :
    ∃ b : l1Chebyshev ρ, (∀ m : ℕ, b.toSeq (Int.negSucc m) = 0) ∧
      ‖b‖ ≤ endpoint ρ ^ n * (T ℝ k).eval (endpoint ρ) ∧
      ∀ t : ℝ, |t| ≤ 1 ∨ t = endpoint ρ → b.eval t = t ^ n * (T ℝ k).eval t := by
  induction n generalizing k with
  | zero =>
    rw [← T_natAbs ℝ k]
    refine ⟨l1Chebyshev.single k.natAbs (halfStore k.natAbs), ?_, ?_, ?_⟩
    · intro m
      rw [toSeq_single, ite_eq_right (by omega)]
    · rw [pow_zero, one_mul, l1Chebyshev.norm_single, Int.natAbs_natCast]
      generalize k.natAbs = j
      by_cases hj : j = 0
      · simp [hj, halfStore]
      · rw [halfStore, ite_eq_right hj, abs_of_pos (by norm_num)]
        linarith [mode_price ρ j, pow_nonneg (inv_nonneg.mpr ρ.coe_pos.le) j]
    · intro t _
      simpa using atom_eval ρ k.natAbs t
  | succ n ih =>
    obtain ⟨b, hb, nb, eb⟩ := ih (k + 1)
    obtain ⟨c, hc, nc, ec⟩ := ih (k - 1)
    have pair (x : ℝ) : (T ℝ (k + 1)).eval x + (T ℝ (k - 1)).eval x =
        2 * (T ℝ k).eval x * x := by
      rw [← Polynomial.eval_add, ← T_mul_T ℝ k 1, T_one, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X]
    refine ⟨(1 / 2 : ℝ) • (b + c), ?_, ?_, ?_⟩
    · intro m
      simp [hb m, hc m]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add nb nc))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
      rw [← mul_add, pair, pow_succ]
      ring
    · intro t ht
      rw [l1Chebyshev.eval_smul, read_add _ _ ht, eb t ht, ec t ht, ← mul_add, pair, pow_succ]
      ring

private theorem monomial (ρ : PosReal) [Fact (1 ≤ (ρ : ℝ))] (n : ℕ) :
    ∃ b : l1Chebyshev ρ, (∀ m : ℕ, b.toSeq (Int.negSucc m) = 0) ∧
      ‖b‖ ≤ endpoint ρ ^ n ∧ ∀ t : ℝ, |t| ≤ 1 ∨ t = endpoint ρ → b.eval t = t ^ n := by
  simpa using column ρ n 0

private def mode (ρ : PosReal) [Fact (1 ≤ (ρ : ℝ))] (n : ℕ) := (monomial ρ n).choose

private theorem mode_bound (h : ((ρ : ℝ) + (ρ : ℝ)⁻¹) / 2 ≤ (s : ℝ)) (n : ℕ) :
    ‖mode ρ n‖ ≤ 1 * FiberTrivialization.weight (E := geomFiber ℝ s) n := by
  rw [geomFiber_weight, one_mul]
  exact (monomial ρ n).choose_spec.2.1.trans
    (pow_le_pow_left₀ (by have := ρ.coe_pos; positivity : 0 ≤ ((ρ : ℝ) + (ρ : ℝ)⁻¹) / 2) h n)

/-- Bounded linear re-expansion at the same argument in one-sided Chebyshev storage.
Use the symmetric extension for products, as raw convolution omits the reflected modes. -/
def toChebyshev (h : ((ρ : ℝ) + (ρ : ℝ)⁻¹) / 2 ≤ (s : ℝ)) :
    l1Weighted s →L[ℝ] l1Chebyshev ρ :=
  lpOneAlg.liftCLM (mode ρ) 1 (mode_bound h)

/-- The conversion does not increase the stored coefficient norm. -/
theorem norm_toChebyshev_le (h : ((ρ : ℝ) + (ρ : ℝ)⁻¹) / 2 ≤ (s : ℝ)) (a : l1Weighted s) :
    ‖toChebyshev h a‖ ≤ ‖a‖ :=
  (lpOneAlg.norm_liftCLM_apply_le (mode ρ) 1 (mode_bound h) a).trans_eq (one_mul _)

/-- The output has no negative slots, as needed by one-sided separation. -/
theorem toChebyshev_negSucc (h : ((ρ : ℝ) + (ρ : ℝ)⁻¹) / 2 ≤ (s : ℝ))
    (a : l1Weighted s) (k : ℕ) : (toChebyshev h a).toSeq (Int.negSucc k) = 0 := by
  let L : l1Chebyshev ρ →L[ℝ] ℝ := lpOneAlg.coeffCLM (Int.negSucc k)
  change L (toChebyshev h a) = 0
  rw [toChebyshev, lpOneAlg.liftCLM_apply,
    L.map_tsum (lpOneAlg.liftCLM_summable (mode ρ) (mode_bound h) a)]
  refine Eq.trans ?_ (show (∑' _ : ℕ, (0 : ℝ)) = 0 by simp)
  apply tsum_congr
  intro n
  rw [map_smul, show L (mode ρ n) = 0 from (monomial ρ n).choose_spec.1 k, smul_zero]

/-- The two expansions represent the same function on the unit interval. -/
theorem eval_toChebyshev (h : ((ρ : ℝ) + (ρ : ℝ)⁻¹) / 2 ≤ (s : ℝ))
    (a : l1Weighted s) (t : ℝ) (ht : |t| ≤ 1) :
    (toChebyshev h a).eval t = a.eval t := by
  let L : l1Chebyshev ρ →L[ℝ] ℝ := l1Chebyshev.evalAtCLM t ht
  change L (toChebyshev h a) = _
  rw [toChebyshev, lpOneAlg.liftCLM_apply,
    L.map_tsum (lpOneAlg.liftCLM_summable (mode ρ) (mode_bound h) a)]
  exact tsum_congr fun n => by
    rw [map_smul, show L (mode ρ n) = t ^ n from (monomial ρ n).choose_spec.2.2 t (.inl ht)]
    rfl

-- Evaluation at the exterior endpoint costs at most twice the stored norm.
-- Only nonnegative slots are read, even for an arbitrary competing conversion.
private theorem endpoint_bound (b : l1Chebyshev ρ) :
    |b.eval (endpoint ρ)| ≤ 2 * ‖b‖ := by
  have hs := (summable_norm_natCast b).comp_injective (add_left_injective 1)
  have ht := (endpoint_summable b).hasSum.norm_le_of_bounded hs.hasSum
    (fun k => endpoint_term b (k + 1))
  rw [Real.norm_eq_abs] at ht
  simp only [Function.comp_def] at ht
  have hn := OneSided.norm_restr_le b
  rw [OneSided.norm_restr_eq_tsum, (summable_norm_natCast b).tsum_eq_zero_add,
    norm_fiber_natCast b 0] at hn
  simp only [Nat.cast_zero, pow_zero, mul_one] at hn
  rw [l1Chebyshev.eval]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two]
  linarith [abs_nonneg (b.toSeq 0)]

private theorem read_monomial (n : ℕ) (b : l1Chebyshev ρ)
    (hb : ∀ t : ℝ, |t| ≤ 1 → b.eval t = t ^ n) : b.eval (endpoint ρ) = endpoint ρ ^ n := by
  let c := natEmbed (OneSided.restr b)
  have hc (t : ℝ) : c.eval t = b.eval t := by
    simp only [c, l1Chebyshev.eval, natEmbed_toSeq, Int.natCast_nonneg, le_refl, ite_true,
      Int.toNat_natCast, Int.toNat_zero, OneSided.restr_toSeq, Nat.cast_zero]
  have he : c = mode ρ n := by
    refine l1Chebyshev.eq_of_eval_eq (natEmbed_toSeq_negSucc _) (monomial ρ n).choose_spec.1 ?_
    intro t ht
    rw [hc, hb _ (abs_le.mpr ht)]
    exact ((monomial ρ n).choose_spec.2.2 t (.inl (abs_le.mpr ht))).symm
  rw [← hc, he]
  exact (monomial ρ n).choose_spec.2.2 _ (.inr rfl)

/-- Exact threshold for a bounded real linear conversion preserving the represented
function. Necessity uses only single monomials. It imposes no restriction on the
unused negative slots and does not require the conversion to be contractive. -/
theorem exists_toChebyshev_iff (s ρ : PosReal) [Fact (1 ≤ (ρ : ℝ))] :
    (∃ F : l1Weighted s →L[ℝ] l1Chebyshev ρ,
      ∀ a t, |t| ≤ 1 → (F a).eval t = a.eval t) ↔
    ((ρ : ℝ) + (ρ : ℝ)⁻¹) / 2 ≤ (s : ℝ) := by
  refine ⟨?_, fun h => ⟨toChebyshev h, eval_toChebyshev h⟩⟩
  rintro ⟨F, hF⟩
  change endpoint ρ ≤ (s : ℝ)
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * ‖F‖) ((one_lt_div s.coe_pos).mpr h)
  rw [div_pow, lt_div_iff₀ (pow_pos s.coe_pos n)] at hn
  let a : l1Weighted s := l1Weighted.single n 1
  have ha : ‖a‖ = (s : ℝ) ^ n := by simp [a, l1Weighted.norm_single]
  have he (t : ℝ) (ht : |t| ≤ 1) : (F a).eval t = t ^ n := by
    rw [hF a t ht]
    simp [a, l1Weighted.eval, ite_mul]
  have hi := endpoint_bound (F a)
  rw [read_monomial n _ he] at hi
  apply hn.not_ge
  refine (le_abs_self _).trans (hi.trans ?_)
  rw [mul_assoc, ← ha]
  exact mul_le_mul_of_nonneg_left (F.le_opNorm a) (by norm_num)

end RadiiPolynomial.l1Weighted

end
