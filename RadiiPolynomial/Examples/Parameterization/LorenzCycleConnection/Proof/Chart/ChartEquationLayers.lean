import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartLayers

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartRecurrence

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.PhysicalChart

/-! The nonlinear chart equations are equivalent to the two lead
equations and the ordered homological equations above them. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
open RadiiPolynomial RadiiPolynomial.lpOneAlg Finset
open RadiiPolynomial.Parameterization.HomologicalInverse
variable (ν : PosReal) [Fact (1≤(ν:ℝ))]

private theorem slice_sub (x y : FT ν) (n : ℕ) :
    ftSlice ν (x-y) n=ftSlice ν x n-ftSlice ν y n := by
  apply ext_toRealSeq
  funext k
  simp only [coeff_ftSlice,toRealSeq_sub,Pi.sub_apply]

private theorem slice_smul (c : ℂ) (x : FT ν) (n : ℕ) :
    ftSlice ν (c • x) n=c • ftSlice ν x n := by
  apply ext_toRealSeq
  funext k
  rw [coeff_ftSlice,toRealSeq_smul,Pi.smul_apply,toRealSeq_smul,Pi.smul_apply,coeff_ftSlice]

private theorem slice_one (n : ℕ) :
    ftSlice ν (1:FT ν) n=if n=0 then (1:Layer ν) else 0 := by
  apply ext_toRealSeq
  funext k
  by_cases h : n=0
  · subst n
    rw [ite_eq_left rfl,coeff_ftSlice,toRealSeq_one_fun,toRealSeq_one_fun]
    by_cases hk : k=0
    · subst k
      rw [show ((0:ℕ),(0:ℤ))=(0:ℕ×ℤ) from rfl]
      simp [DiscreteConvolution.addDelta]
    · simp [DiscreteConvolution.addDelta,hk]
  · rw [ite_eq_right h,coeff_ftSlice,toRealSeq_one_fun,toRealSeq_zero]
    simp [DiscreteConvolution.addDelta,h]

private theorem slice_scalar_mul (r : ℂ) (x : FT ν) (n : ℕ) :
    ftSlice ν ((algebraMap ℂ (FT ν) r)*x) n=r • ftSlice ν x n := by
  rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,slice_smul]

private theorem slice_const (r : ℂ) (n : ℕ) :
    ftSlice ν (algebraMap ℂ (FT ν) r) n =
      if n=0 then algebraMap ℂ (Layer ν) r else 0 := by
  rw [Algebra.algebraMap_eq_smul_one,slice_smul,slice_one]
  split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]

private theorem positive_product (a b : FT ν) {n : ℕ} (hn : 0<n) :
    ftSlice ν (a*b) n =
      ftSlice ν a 0*ftSlice ν b n+
      ftSlice ν a n*ftSlice ν b 0+
      ∑ q∈antidiagonal n, if 0<q.1 ∧ 0<q.2 then ftSlice ν a q.1*ftSlice ν b q.2 else 0 := by
  rw [ftSlice_product ν]
  have hf (q : ℕ×ℕ) (hq : q∈antidiagonal n) :
      ftSlice ν a q.1 * ftSlice ν b q.2 =
        (if q=(0,n) then ftSlice ν a 0*ftSlice ν b n else 0)+
        (if q=(n,0) then ftSlice ν a n*ftSlice ν b 0 else 0)+
        (if 0<q.1 ∧ 0<q.2 then ftSlice ν a q.1*ftSlice ν b q.2 else 0) := by
    have he := mem_antidiagonal.mp hq
    rcases q with ⟨i,j⟩
    change i+j=n at he
    by_cases hi : i=0
    · have hj : j=n := by omega
      subst i; subst j
      simp [hn,hn.ne']
    by_cases hj : j=0
    · have hi' : i=n := by omega
      subst j; subst i
      simp [hn,hn.ne']
    · simp [hi,hj,Nat.pos_of_ne_zero hi,Nat.pos_of_ne_zero hj]
  rw [Finset.sum_congr rfl hf,Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',mem_antidiagonal,zero_add,add_zero,ite_true]

def cycleField (p : Stage ν) : Stage ν :=
  WithLp.toLp 1 ![10*(p 1-p 0),p 0*(28-p 2)-p 1,p 0*p 1-(8/3:ℂ) • p 2]

theorem field_zero_section (a : Fin 3→FT ν) (p : Stage ν)
    (ha : ∀ i, ftSlice ν (a i) 0=p i) (i : Fin 3) :
    ftSlice ν (fieldFT ν a i) 0=cycleField ν p i := by
  have ha' (x y : FT ν) : ftSlice ν (x*y) 0=ftSlice ν x 0*ftSlice ν y 0 := by
    rw [ftSlice_product ν]
    simp
  fin_cases i
  · change ftSlice ν (10*(a 1-a 0)) 0=10*(p 1-p 0)
    rw [show (10:FT ν)=algebraMap ℂ (FT ν) 10 by rw [map_ofNat],
      slice_scalar_mul,slice_sub,ha,ha,Algebra.smul_def,map_ofNat]
  · change ftSlice ν (a 0*(28-a 2)-a 1) 0=p 0*(28-p 2)-p 1
    have h28 : ftSlice ν (28:FT ν) 0=28 := by
      rw [show (28:FT ν)=algebraMap ℂ (FT ν) 28 by rw [map_ofNat],
        slice_const,ite_eq_left rfl,map_ofNat]
    simp only [slice_sub,ha',ha,h28]
  · change ftSlice ν (a 0*a 1-(8/3:ℂ) • a 2) 0=p 0*p 1-(8/3:ℂ) • p 2
    simp only [slice_sub,slice_smul,ha',ha]

theorem forcing_apply (p : ℕ→Stage ν) (n : ℕ) (i : Fin 3) :
    (forcing ν p n) i=∑ q∈antidiagonal n,
      (if 0<q.1 ∧ 0<q.2 then stageQuad ν (p q.1) (p q.2) else 0) i := by
  change stageComponent ν i (∑ q∈antidiagonal n, _)=_
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

theorem field_positive_section (p : ℕ→Stage ν) (hm : Summable fun n=>‖p n‖)
    {n : ℕ} (hn : 0<n) (i : Fin 3) :
    ftSlice ν (fieldFT ν (joinLayers ν p hm) i) n =
      (linearization ν (p 0) (p n) + forcing ν p n) i := by
  let a := joinLayers ν p hm
  have fs (j : Fin 3) (m : ℕ) : ftSlice ν (a j) m=p m j := slice_joinLayers ν p hm j m
  have fmul (j m : Fin 3) := positive_product ν (a j) (a m) hn
  have h0 : (forcing ν p n) 0=0 := by
    rw [forcing_apply]
    apply Finset.sum_eq_zero
    intro q _
    by_cases h : 0<q.1 ∧ 0<q.2 <;> simp [h,stageQuad]
  have h1 : (forcing ν p n) 1= -∑ q∈antidiagonal n,
      if 0<q.1 ∧ 0<q.2 then p q.1 0 * p q.2 2 else 0 := by
    rw [forcing_apply,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : 0<q.1 ∧ 0<q.2 <;> simp [h,stageQuad]
  have h2 : (forcing ν p n) 2=∑ q∈antidiagonal n,
      if 0<q.1 ∧ 0<q.2 then p q.1 0*p q.2 1 else 0 := by
    rw [forcing_apply]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : 0<q.1 ∧ 0<q.2 <;> simp [h,stageQuad]
  fin_cases i
  · change ftSlice ν (10*(a 1-a 0)) n=(linearization ν (p 0) (p n)+forcing ν p n) 0
    rw [show (10:FT ν)=algebraMap ℂ (FT ν) 10 by rw [map_ofNat],slice_scalar_mul,slice_sub,fs,fs,
      PiLp.add_apply,linearization_apply,Fin.sum_univ_three,h0,add_zero]
    simp [linearizationMatrix,Algebra.smul_def,map_ofNat]; ring
  · change ftSlice ν (a 0*(28-a 2)-a 1) n=(linearization ν (p 0) (p n)+forcing ν p n) 1
    rw [mul_sub,mul_comm (a 0) 28,show (28:FT ν)=algebraMap ℂ (FT ν) 28 by rw [map_ofNat],
      slice_sub,slice_sub,slice_scalar_mul,fmul 0 2]
    simp [fs,PiLp.add_apply,linearization_apply,Fin.sum_univ_three,linearizationMatrix,h1,Algebra.smul_def,map_ofNat]; ring
  · change ftSlice ν (a 0*a 1-(8/3:ℂ) • a 2) n=(linearization ν (p 0) (p n)+forcing ν p n) 2
    rw [slice_sub,slice_smul,fmul 0 1]
    simp [fs,PiLp.add_apply,linearization_apply,Fin.sum_univ_three,linearizationMatrix,h2,Algebra.smul_def]; ring

theorem chart_equation_from_layers (p : ℕ→Stage ν) (hm : Summable fun n=>‖p n‖)
    (ω ell : ℝ)
    (h0 : ∀ i k, denominator ω ell 0 k*coeff (p 0) i k=coeff (cycleField ν (p 0)) i k)
    (hS : ∀ n>0, HomologicalEq ω ell n (linearization ν (p 0)) (p n) (forcing ν p n)) :
    ChartEquation ν (joinLayers ν p hm) ω ell := by
  rintro i ⟨n,k⟩
  change denominator ω ell n k * coeff (p n) i k =
    toRealSeq (ftSlice ν (fieldFT ν (joinLayers ν p hm) i) n) k
  cases n with
  | zero =>
    rw [field_zero_section ν _ (p 0) (fun j=>slice_joinLayers ν p hm j 0)]
    exact h0 i k
  | succ n =>
    rw [field_positive_section ν p hm (Nat.succ_pos _),PiLp.add_apply,toRealSeq_add,Pi.add_apply]
    simpa only [coeff,add_comm] using sub_eq_iff_eq_add.mp (hS _ (Nat.succ_pos _) i k)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
