import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CosineSections
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SeriesParity
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.BoundaryBudget

noncomputable section
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell MeasureTheory Complex
open scoped BigOperators ComplexConjugate

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

theorem realEven_bridge {x : SeriesL2} (xe : SeriesEven x) (xr : SeriesReal x) :
    IsRealEvenSeries x := by
  refine ⟨xe,?_⟩
  intro k
  apply Complex.ext
  · simp
  · simp [xr k]

theorem real_bridge {x : SeriesL2} (h : IsRealEvenSeries x) : SeriesReal x := by
  intro k
  have he := congrArg Complex.im (h.2 k)
  rw [Complex.conj_im] at he
  linarith

theorem low_real {N : ℕ} {x : SeriesL2} (h : SeriesReal x) : SeriesReal (lowCut N x) := by
  intro k
  rw [lowCut_coeff]
  split_ifs <;> simp [h k]

theorem norm_sq_high_supported {N M : ℕ} {x : SeriesL2} (he : SeriesEven x)
    (low : ∀ k, k.natAbs ≤ N → x k=0)
    (high : ∀ k, N+M < k.natAbs → x k=0) :
    ‖x‖^2 = ∑ i : Fin M, 2*‖x ((N+1+i.val:ℕ):ℤ)‖^2 := by
  have hcut : lowCut (N+M) x=x := by
    ext k
    rw [lowCut_coeff]
    split_ifs with h
    · rfl
    · exact (high k (by omega)).symm
  have hs := head_sq he (N+M)
  rw [hcut] at hs
  calc
    _ = ∑ j : Fin (N+M+1), positiveMass j.val*‖x (j.val:ℤ)‖^2 := hs
    _ = ∑ j : Fin (N+1+M), positiveMass j.val*‖x (j.val:ℤ)‖^2 := by
      let f := fun j : ℕ => positiveMass j*‖x (j:ℤ)‖^2
      change (∑ j : Fin (N+M+1), f j.val) = ∑ j : Fin (N+1+M), f j.val
      rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range,Nat.add_right_comm N M 1]
    _ = _ := by
      rw [Fin.sum_univ_add]
      have h₁ : (∑ j : Fin (N+1), positiveMass (Fin.castAdd M j).val*
          ‖x ((Fin.castAdd M j).val:ℤ)‖^2) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [low _ (by simpa only [Fin.val_castAdd,Int.natAbs_natCast] using Nat.le_of_lt_succ j.isLt)]
        simp
      rw [h₁,zero_add]
      apply Finset.sum_congr rfl
      intro j _
      simp [positiveMass,Fin.val_natAdd]

theorem boundaryWeight_modeMass (j : ℕ) :
    (boundaryColumnWeight j:ℝ)=2/(modeMass j)^2 := by
  rw [modeMass_sq]
  by_cases h : j=0 <;> norm_num [h,boundaryColumnWeight,positiveMass]

/-- Weighted Cauchy–Schwarz on one folded column block. The two output
copies are explicit in the left factor. -/
theorem folded_row_sq {n : ℕ} (a : Fin n → ℂ) (c : Fin n → ℝ) :
    2*‖∑ j : Fin n, a j * (c j:ℂ)‖^2 ≤
      (∑ j : Fin n, (boundaryColumnWeight j.val:ℝ)*(c j)^2) *
        ∑ j : Fin n, positiveMass j.val*‖a j‖^2 := by
  let f := fun j : Fin n => |c j|/modeMass j.val
  let g := fun j : Fin n => modeMass j.val*‖a j‖
  have h0 : ‖∑ j : Fin n, a j * (c j:ℂ)‖ ≤ ∑ j : Fin n, f j*g j := by
    refine (norm_sum_le _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro j _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    unfold f g
    field_simp [(RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell.modeMass_pos j.val).ne']
  have h := (pow_le_pow_left₀ (norm_nonneg _) h0 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g)
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)).trans_eq ?_
  have hF : 2*(∑ j : Fin n, f j^2) =
      ∑ j : Fin n, (boundaryColumnWeight j.val:ℝ)*(c j)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [boundaryWeight_modeMass]
    unfold f
    rw [div_pow,sq_abs]
    ring
  have hG : (∑ j : Fin n, g j^2) =
      ∑ j : Fin n, positiveMass j.val*‖a j‖^2 := by
    apply Finset.sum_congr rfl
    intro j _
    unfold g
    rw [mul_pow,modeMass_sq]
  rw [← mul_assoc,hF,hG]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
