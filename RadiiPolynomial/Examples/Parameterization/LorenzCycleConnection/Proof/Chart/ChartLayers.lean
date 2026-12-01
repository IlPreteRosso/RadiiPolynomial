import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartEvaluation

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.FlatStage

/-! Reindexing the coefficient product over the finite Taylor
antidiagonal and the full signed Fourier convolution. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart

open RadiiPolynomial RadiiPolynomial.lpOneAlg Finset
open RadiiPolynomial.Parameterization.HomologicalInverse
open scoped ENNReal
variable (ν : PosReal) [Fact (1≤(ν:ℝ))]

theorem component_weight_sum (x : Stage ν) (i : Fin 3) :
    (∑' k : ℤ, ‖coeff x i k‖*(ν:ℝ)^k.natAbs)=‖x i‖ := by
  rw [norm_eq_tsum]
  apply tsum_congr
  intro k
  rw [norm_eq_abs_toReal_mul_weight,geomFiberZ_weight]
  rfl

omit [Fact (1 ≤ ↑ν)] in
theorem component_weight_summable (x : Stage ν) (i : Fin 3) :
    Summable (fun k : ℤ => ‖coeff x i k‖*(ν:ℝ)^k.natAbs) := by
  apply (summable_norm (x i)).congr
  intro k
  rw [norm_eq_abs_toReal_mul_weight,geomFiberZ_weight]
  rfl

private theorem join_mem (p : ℕ→Stage ν) (hm : Summable fun n => ‖p n‖) (i : Fin 3) :
    WeightedLp.MemL1v (prodWeight tWeight (fWeight ν))
      (fun q : ℕ×ℤ => coeff (p q.1) i q.2) := by
  change Summable (fun q : ℕ×ℤ => ‖coeff (p q.1) i q.2‖*((1:ℝ)*(ν:ℝ)^q.2.natAbs))
  simp only [one_mul]
  apply (summable_prod_of_nonneg (fun q : ℕ×ℤ =>
    mul_nonneg (norm_nonneg _) (pow_nonneg ν.coe_pos.le _))).mpr
  refine ⟨fun n => component_weight_summable ν (p n) i,?_⟩
  simp_rw [component_weight_sum]
  refine hm.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [stage_norm ν]
  exact single_le_sum (fun j _=>norm_nonneg _) (mem_univ i)

def joinLayers (p : ℕ→Stage ν) (hm : Summable fun n => ‖p n‖) (i : Fin 3) : FT ν :=
  WeightedLp.ofRaw (fun q : ℕ×ℤ => coeff (p q.1) i q.2) (join_mem ν p hm i)

@[simp] theorem coeff_joinLayers (p : ℕ→Stage ν) (hm : Summable fun n => ‖p n‖) (i : Fin 3) (n : ℕ) (k : ℤ) :
    toRealSeq (joinLayers ν p hm i) (n,k)=coeff (p n) i k := rfl

section
omit [Fact (1 ≤ ↑ν)]

private theorem slice_mem (a : FT ν) (n : ℕ) :
    WeightedLp.MemL1v (fun k : ℤ => (ν:ℝ)^k.natAbs) (fun k => toRealSeq a (n,k)) := by
  have inj : Function.Injective (fun k : ℤ=>(n,k)) := fun k l h=>congrArg Prod.snd h
  refine ((summable_norm a).comp_injective inj).congr fun k => ?_
  rw [Function.comp_apply,norm_eq_abs_toReal_mul_weight,WeightedScalar.fiberTrivialization_weight]
  simp [prodWeight,tWeight,fWeight]

def ftSlice (a : FT ν) (n : ℕ) : Layer ν :=
  WeightedLp.ofRaw (fun k => toRealSeq a (n,k)) (slice_mem ν a n)

@[simp] theorem coeff_ftSlice (a : FT ν) (n : ℕ) (k : ℤ) :
    toRealSeq (ftSlice ν a n) k=toRealSeq a (n,k) := rfl

end

theorem slice_joinLayers (p : ℕ→Stage ν) (hm : Summable fun n => ‖p n‖) (i : Fin 3) (n : ℕ) :
    ftSlice ν (joinLayers ν p hm i) n=p n i := by
  apply ext_toRealSeq
  funext k
  rfl

private def fiberReindex (n : ℕ) (k : ℤ) :
    ({q // q∈antidiagonal n} × ℤ) ≃ _root_.DiscreteConvolution.addFiber (n,k) where
  toFun q := ⟨((q.1.val.1,k-q.2),(q.1.val.2,q.2)),_root_.DiscreteConvolution.mem_addFiber.mpr (by
      ext
      · exact mem_antidiagonal.mp q.1.property
      · simp)⟩
  invFun q := (⟨(q.val.1.1,q.val.2.1),mem_antidiagonal.mpr (congrArg Prod.fst
    (_root_.DiscreteConvolution.mem_addFiber.mp q.property))⟩,q.val.2.2)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨n₁,k₁⟩,⟨n₂,k₂⟩⟩,h⟩
    apply Subtype.ext
    have he := congrArg Prod.snd (_root_.DiscreteConvolution.mem_addFiber.mp h)
    change k₁+k₂=k at he
    simp only [Prod.mk.injEq, true_and, and_true]
    omega

private theorem norm_ft_coeff_le (a : FT ν) (p : ℕ×ℤ) : ‖toRealSeq a p‖≤‖a‖ := by
  apply (le_mul_of_one_le_right (norm_nonneg _) (ftWeight_ge_one ν p)).trans
  rw [←norm_eq_abs_toReal_mul_weight]
  exact RadiiPolynomial.lpOneAlg.norm_apply_le_norm a p

theorem ftSlice_product (a b : FT ν) (n : ℕ) :
    ftSlice ν (a*b) n =
      ∑ q∈antidiagonal n, ftSlice ν a q.1 * ftSlice ν b q.2 := by
  apply ext_toRealSeq
  funext k
  rw [coeff_ftSlice,toRealSeq_mul_fun,_root_.DiscreteConvolution.addRingConvolution_apply,
    ←(fiberReindex n k).tsum_eq,toRealSeq_finset_sum,←sum_attach]
  have hs : Summable fun q : ({q // q∈antidiagonal n}×ℤ) =>
      toRealSeq a (q.1.val.1,k-q.2)*toRealSeq b (q.1.val.2,q.2) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _=>norm_nonneg _)).mpr
    refine ⟨fun q=>?_,Summable.of_finite⟩
    have hj : Function.Injective (fun l : ℤ=>(q.val.2,l)) := fun j l h=>congrArg Prod.snd h
    refine (((ft_abs_summable ν b).comp_injective hj).mul_left ‖a‖).of_nonneg_of_le (fun _=>norm_nonneg _) fun l=> ?_
    rw [norm_mul,Function.comp_apply]
    exact mul_le_mul_of_nonneg_right (norm_ft_coeff_le ν a _) (norm_nonneg _)
  change (∑' q : ({q // q∈antidiagonal n}×ℤ),
      toRealSeq a (q.1.val.1,k-q.2)*toRealSeq b (q.1.val.2,q.2)) = _
  rw [hs.tsum_prod,tsum_fintype]
  apply sum_congr (by ext; simp)
  intro q _
  rw [toRealSeq_mul_tsum]
  rfl

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
