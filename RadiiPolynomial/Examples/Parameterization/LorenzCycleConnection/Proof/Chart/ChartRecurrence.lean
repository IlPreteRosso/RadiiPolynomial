import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.LayerField

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartMajorant

/-! Coefficients of the full chart obtained from the triangular
homological equations and the first two supplied Fourier layers. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
open RadiiPolynomial
open Finset
open scoped ENNReal
variable (ν : PosReal) [Fact (1≤(ν:ℝ))]

def forcing (p : ℕ→Stage ν) (n : ℕ) : Stage ν :=
  ∑ q ∈ antidiagonal n, if 0<q.1 ∧ 0<q.2 then stageQuad ν (p q.1) (p q.2) else 0

def chartCoeffs (a b : Stage ν) (R : ℕ→Stage ν→L[ℂ] Stage ν) (n : ℕ) : Stage ν :=
  n.strongRecOn fun m ih =>
    if m=0 then a else if m=1 then b else
      R m (∑ q ∈ (antidiagonal m).attach,
        if h : 0<q.val.1 ∧ 0<q.val.2 then
          have he : q.val.1+q.val.2=m := mem_antidiagonal.mp q.property
          stageQuad ν (ih q.val.1 (by omega)) (ih q.val.2 (by omega))
        else 0)

theorem chart_zero (a b : Stage ν) (R : ℕ→Stage ν→L[ℂ] Stage ν) :
    chartCoeffs ν a b R 0=a := by
  rw [chartCoeffs,Nat.strongRecOn_eq,ite_eq_left rfl]

theorem chart_one (a b : Stage ν) (R : ℕ→Stage ν→L[ℂ] Stage ν) :
    chartCoeffs ν a b R 1=b := by
  rw [chartCoeffs,Nat.strongRecOn_eq,ite_eq_right (by decide : (1:ℕ)≠0),ite_eq_left rfl]

theorem chart_recurrence (a b : Stage ν) (R : ℕ→Stage ν→L[ℂ] Stage ν) {n : ℕ}
    (hn : 2≤n) : chartCoeffs ν a b R n=R n (forcing ν (chartCoeffs ν a b R) n) := by
  conv_lhs => rw [chartCoeffs,Nat.strongRecOn_eq]
  rw [ite_eq_right (by omega : n≠0),ite_eq_right (by omega : n≠1)]
  conv_rhs => rw [forcing,←Finset.sum_attach]
  congr 1

def positiveMass (p : ℕ→Stage ν) (n : ℕ) : ℝ :=
  if n=0 then 0 else ‖p n‖

theorem positiveMass_nonneg (p : ℕ→Stage ν) (n : ℕ) : 0≤positiveMass ν p n := by
  unfold positiveMass
  split_ifs <;> positivity

theorem forcing_mass_le (p : ℕ→Stage ν) (n : ℕ) :
    ‖forcing ν p n‖≤conv (positiveMass ν p) (positiveMass ν p) n := by
  unfold forcing conv
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro q hq
  by_cases h : 0<q.1 ∧ 0<q.2
  · rw [ite_eq_left h]
    simpa only [positiveMass,ite_eq_right (Nat.ne_of_gt h.1),ite_eq_right (Nat.ne_of_gt h.2)] using
      stageQuad_bound ν (p q.1) (p q.2)
  · rw [ite_eq_right h,norm_zero]
    exact mul_nonneg (positiveMass_nonneg ν p _) (positiveMass_nonneg ν p _)

theorem chart_layer_rows (a b : Stage ν) (R : ℕ→Stage ν→L[ℂ] Stage ν)
    (ω ell : ℝ) (B : Stage ν→L[ℂ] Stage ν)
    (hR : ∀ n≥2, ∀ y, HomologicalEq ω ell n B (R n y) y)
    (n : ℕ) (hn : 2≤n) :
    let p := chartCoeffs ν a b R
    HomologicalEq ω ell n B (p n) (forcing ν p n) := by
  change HomologicalEq ω ell n B (chartCoeffs ν a b R n) (forcing ν (chartCoeffs ν a b R) n)
  rw [chart_recurrence ν a b R hn]
  exact hR n hn _

/-- The first weighted Taylor moment comes from the reciprocal-order
return bound. The forcing estimate uses only the finite lead. -/
theorem chart_summability (a₀ a₁ : Stage ν) (R : ℕ→Stage ν→L[ℂ] Stage ν)
    (N : ℕ) (hN : 1≤N) (C F G r U : ℝ)
    (hC : 0≤C) (hG : 0≤G) (hr : 0≤r) (hU : 0≤U)
    (hR : ∀ n>N, ‖R n‖≤G)
    (hFirst : ∀ n>N, (n:ℝ)*‖R n‖≤U)
    (hLead : let b := low N (positiveMass ν (chartCoeffs ν a₀ a₁ R)); (∑' n,b n)≤C)
    (hForce : let b := low N (positiveMass ν (chartCoeffs ν a₀ a₁ R));
      (∑' n,high N (conv b b) n)≤F)
    (hGate : G*(F+2*C*r+r^2)≤r) :
    let p := chartCoeffs ν a₀ a₁ R
    Summable (fun n : ℕ => ‖p n‖) ∧
      Summable (fun n : ℕ => (n:ℝ)*‖p n‖) ∧
      (∑' n, high N (positiveMass ν p) n)≤r := by
  let p := chartCoeffs ν a₀ a₁ R
  let z := positiveMass ν p
  have hz : ∀ n, 0≤z n := positiveMass_nonneg ν p
  have hz0 : z 0=0 := rfl
  have hp (n : ℕ) (hn : N<n) : z n=‖p n‖ := by
    have hn' : n≠0 := by omega
    simp only [z,positiveMass,ite_eq_right hn']
  have hrec (n : ℕ) (hn : N<n) : z n≤G*conv z z n := by
    rw [hp n hn,show p n=R n (forcing ν p n) from chart_recurrence ν a₀ a₁ R (by omega)]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hR n hn) (forcing_mass_le ν p n) (norm_nonneg _) hG)
  have hs := tail_majorant z N C F G r hz hz0 hC hG hr hLead hForce hrec hGate
  have hM1 (n : ℕ) (hn : N<n) : (n:ℝ)*z n≤U*conv z z n := by
    rw [hp n hn,show p n=R n (forcing ν p n) from chart_recurrence ν a₀ a₁ R (by omega)]
    have he := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (R n) (forcing ν p n))
      (Nat.cast_nonneg n : 0≤(n:ℝ))
    rw [←mul_assoc] at he
    exact he.trans (mul_le_mul (hFirst n hn) (forcing_mass_le ν p n) (norm_nonneg _) hU)
  have hm := moment_majorant hU hz hs.1 hM1
  have hclose : (fun n : ℕ => ‖p n‖) = z+Pi.single 0 ‖p 0‖ := by
    funext n
    by_cases hn : n=0
    · subst n; simp [z,positiveMass]
    · simp [z,positiveMass,hn,Pi.single_eq_of_ne]
  have h1 : Summable (Pi.single (0:ℕ) ‖p 0‖) := by
    apply summable_of_ne_finset_zero (s:={0})
    intro n hn
    exact Pi.single_eq_of_ne (by simpa only [mem_singleton] using hn) _
  refine ⟨hclose ▸ hs.1.add h1,?_,hs.2⟩
  apply hm.congr
  intro n
  by_cases hn : n=0
  · simp [hn]
  · simp [z,p,positiveMass,hn]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
