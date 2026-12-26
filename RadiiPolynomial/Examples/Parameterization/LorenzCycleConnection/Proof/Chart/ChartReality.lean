import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartRecurrence

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartEquationLayers

/-! Conjugate reflection preserves the real cycle's ordered
homological equations. Uniqueness of each return fixes its layer. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
open RadiiPolynomial RadiiPolynomial.lpOneAlg Finset
open RadiiPolynomial.Parameterization.HomologicalInverse
open scoped ComplexConjugate
variable (ν : PosReal) [Fact (1≤(ν:ℝ))]

def realLayer (p : Layer ν) : Prop :=
  ∀ k, toRealSeq p (-k)=conj (toRealSeq p k)

def realStage (p : Stage ν) : Prop :=
  ∀ i, realLayer ν (p i)

omit [Fact (1 ≤ ↑ν)] in
private theorem refLayer_mem (a : Layer ν) :
    WeightedLp.MemL1v (fun k : ℤ => (ν:ℝ)^k.natAbs) (fun k=>conj (toRealSeq a (-k))) := by
  have hs : Summable fun k : ℤ=>‖toRealSeq a k‖*(ν:ℝ)^k.natAbs := by
    apply (summable_norm a).congr
    intro k
    rw [norm_eq_abs_toReal_mul_weight,geomFiberZ_weight]
  refine (hs.comp_injective (Equiv.neg ℤ).injective).congr fun k=>?_
  simp [Function.comp_apply]

def reflectLayer (a : Layer ν) : Layer ν :=
  WeightedLp.ofRaw (fun k=>conj (toRealSeq a (-k))) (refLayer_mem ν a)

omit [Fact (1 ≤ (ν : ℝ))] in
@[simp] theorem coeff_reflect (a : Layer ν) (k : ℤ) :
    toRealSeq (reflectLayer ν a) k=conj (toRealSeq a (-k)) := rfl

omit [Fact (1 ≤ (ν : ℝ))] in
theorem reflectLayer_fixed (a : Layer ν) : reflectLayer ν a=a ↔ realLayer ν a := by
  constructor
  · intro h k
    have hh := congrArg (fun x : Layer ν => toRealSeq x (-k)) h
    simpa using hh.symm
  · intro h
    apply ext_toRealSeq
    funext k
    rw [coeff_reflect,h k]
    simp

theorem reflectLayer_mul (a b : Layer ν) :
    reflectLayer ν (a*b)=reflectLayer ν a*reflectLayer ν b := by
  apply ext_toRealSeq
  funext k
  rw [coeff_reflect,toRealSeq_mul_tsum,toRealSeq_mul_tsum,Complex.conj_tsum,
    ←(Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro l
  simp only [Equiv.neg_apply,map_mul,coeff_reflect,neg_sub]
  ring_nf

theorem realLayer_mul {a b : Layer ν} (ha : realLayer ν a) (hb : realLayer ν b) :
    realLayer ν (a*b) := by
  apply (reflectLayer_fixed ν _).mp
  rw [reflectLayer_mul,(reflectLayer_fixed ν a).mpr ha,(reflectLayer_fixed ν b).mpr hb]

private theorem realLayer_zero : realLayer ν 0 := by
  intro k
  simp [toRealSeq_zero]

private theorem realLayer_add (a b : Layer ν) (ha : realLayer ν a) (hb : realLayer ν b) :
    realLayer ν (a+b) := by
  intro k
  simp [toRealSeq_add,Pi.add_apply,ha k,hb k]

private theorem realLayer_neg (a : Layer ν) (ha : realLayer ν a) :
    realLayer ν (-a) := by
  intro k
  simp [toRealSeq_neg,Pi.neg_apply,ha k]

private theorem realLayer_smul (c : ℝ) (a : Layer ν) (ha : realLayer ν a) :
    realLayer ν ((c:ℂ) • a) := by
  intro k
  simp only [toRealSeq_smul,Pi.smul_apply,smul_eq_mul,ha k]
  simp

omit [Fact (1 ≤ ↑ν)] in
private theorem realLayer_one : realLayer ν (1:Layer ν) := by
  intro k
  rw [toRealSeq_one_fun]
  by_cases h : k=0 <;> simp [DiscreteConvolution.addDelta,h]

private theorem realLayer_const (c : ℝ) : realLayer ν (algebraMap ℂ (Layer ν) (c:ℂ)) := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact realLayer_smul ν c _ (realLayer_one ν)

private theorem realLayer_sum {ι : Type*} (s : Finset ι) (f : ι→Layer ν)
    (h : ∀ k∈s, realLayer ν (f k)) : realLayer ν (∑ k ∈ s,f k) := by
  intro k
  rw [toRealSeq_finset_sum,toRealSeq_finset_sum,map_sum]
  exact Finset.sum_congr rfl fun j hj=>h j hj k

theorem realStage_forcing (p : ℕ→Stage ν) (n : ℕ)
    (h : ∀ j<n, realStage ν (p j)) : realStage ν (forcing ν p n) := by
  intro i
  rw [forcing_apply]
  apply realLayer_sum
  intro q hq
  by_cases hq' : 0<q.1 ∧ 0<q.2
  · rw [ite_eq_left hq']
    have he := mem_antidiagonal.mp hq
    have h₁ := h q.1 (by omega)
    have h₂ := h q.2 (by omega)
    fin_cases i <;> simp [stageQuad,realLayer_zero,realLayer_neg,realLayer_mul,h₁ 0,h₂ 1,h₂ 2]
  · rw [ite_eq_right hq',PiLp.zero_apply]
    exact realLayer_zero ν

def reflectStage (a : Stage ν) : Stage ν :=
  WithLp.toLp 1 (fun i => reflectLayer ν (a i))

omit [Fact (1 ≤ (ν : ℝ))] in
@[simp] theorem coeff_reflectStage (a : Stage ν) (i : Fin 3) (k : ℤ) :
    coeff (reflectStage ν a) i k=conj (coeff a i (-k)) := rfl

private theorem matrix_real {a : Stage ν} (h : realStage ν a) (i j : Fin 3) :
    realLayer ν (linearizationMatrix ν a i j) := by
  have h10 : realLayer ν (10 : Layer ν) := by
    simpa only [Complex.ofReal_ofNat,map_ofNat] using realLayer_const ν 10
  have h28 : realLayer ν (28 : Layer ν) := by
    simpa only [Complex.ofReal_ofNat,map_ofNat] using realLayer_const ν 28
  have hr := realLayer_add ν _ _ h28 (realLayer_neg ν _ (h 2))
  have hβ : realLayer ν ((8/3:ℂ) • (1:Layer ν)) := by
    simpa only [Complex.ofReal_div,Complex.ofReal_ofNat] using realLayer_smul ν (8/3) _ (realLayer_one ν)
  fin_cases i <;> fin_cases j <;>
    simp [linearizationMatrix,sub_eq_add_neg,h 0,h 1,h10,hr,realLayer_zero,realLayer_neg,realLayer_one,hβ]

private theorem layer_reflect_lin {a : Stage ν} (h : realStage ν a) (x : Stage ν) (i : Fin 3) :
    (linearization ν a (reflectStage ν x)) i =
      reflectLayer ν (linearization ν a x i) := by
  apply ext_toRealSeq
  funext k
  rw [linearization_apply,coeff_reflect,linearization_apply,toRealSeq_finset_sum,toRealSeq_finset_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change toRealSeq (linearizationMatrix ν a i j * reflectLayer ν (x j)) k =
    conj (toRealSeq (linearizationMatrix ν a i j * x j) (-k))
  have hm (b : Layer ν) : reflectLayer ν (linearizationMatrix ν a i j*b)=
      linearizationMatrix ν a i j*reflectLayer ν b := by
    rw [reflectLayer_mul,(reflectLayer_fixed ν _).mpr (matrix_real ν h i j)]
  rw [←hm,coeff_reflect]

private theorem denominator_reflect (ω ell : ℝ) (n : ℕ) (k : ℤ) :
    denominator ω ell n k=conj (denominator ω ell n (-k)) := by
  simp [denominator]

theorem real_homological_return (ω ell : ℝ) (n : ℕ) (a f x : Stage ν)
    (ha : realStage ν a) (hf : realStage ν f)
    (R : Stage ν→L[ℂ]Stage ν)
    (hR : ∀ u, HomologicalEq ω ell n (linearization ν a) u f ↔ u=R f)
    (h : HomologicalEq ω ell n (linearization ν a) x f) :
    realStage ν x := by
  have hp : HomologicalEq ω ell n (linearization ν a) (reflectStage ν x) f := by
    intro i k
    have he := congrArg conj (h i (-k))
    rw [map_sub,map_mul,←denominator_reflect] at he
    change denominator ω ell n k*coeff (reflectStage ν x) i k-
      toRealSeq ((linearization ν a) (reflectStage ν x) i) k = toRealSeq (f i) k
    have hF := hf i (-k)
    rw [neg_neg] at hF
    rw [coeff_reflectStage,layer_reflect_lin ν ha,coeff_reflect,hF]
    exact he
  have he : reflectStage ν x=x := ((hR _).mp hp).trans ((hR _).mp h).symm
  intro i
  exact (reflectLayer_fixed ν (x i)).mp (congrArg (fun a : Stage ν=>a i) he)

theorem chart_coeffs_real (a b : Stage ν) (R : ℕ→Stage ν→L[ℂ]Stage ν)
    (ha : realStage ν a) (hb : realStage ν b) (ω ell : ℝ)
    (hR : ∀ n≥2, ∀ x f, HomologicalEq ω ell n (linearization ν a) x f ↔ x=R n f) :
    ∀ n, realStage ν (chartCoeffs ν a b R n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2≤n
    · apply real_homological_return ν ω ell n a (forcing ν (chartCoeffs ν a b R) n) _ ha
        (realStage_forcing ν _ n ih) (R n) (fun x=>hR n hn x _)
      rw [chart_recurrence ν a b R hn,hR n hn]
    · interval_cases n
      · rwa [chart_zero]
      · rwa [chart_one]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
