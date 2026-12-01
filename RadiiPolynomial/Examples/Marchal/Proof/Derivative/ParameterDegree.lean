import RadiiPolynomial.Examples.Marchal.Proof.Derivative.StepCarrier

/-! Support in the parameter index is tracked independently of the time
index. Finite parameter degree is preserved by time-only observations. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩
def parameterDegree (N : ℕ) (f : Family) : Prop :=
  ∀ p : ℤ×ℤ, N<p.2.natAbs → toRealSeq f p=0

theorem parameterDegree_mono {N M : ℕ} {f : Family}
    (hf : parameterDegree N f) (hNM : N ≤ M) : parameterDegree M f :=
  fun p h => hf p (hNM.trans_lt h)

theorem parameterDegree_zero (N : ℕ) : parameterDegree N 0 := by
  intro p _
  rw [toRealSeq_zero,Pi.zero_apply]

theorem parameterDegree_one (N : ℕ) : parameterDegree N 1 := by
  intro p hp
  rw [one_eq_single_zero,toRealSeq_single]
  have hp0 : p≠0 := by intro e; subst p; simp at hp
  simp [hp0]

theorem parameterDegree_single (p : ℤ×ℤ) (z : ℂ) (N : ℕ) (h : p.2.natAbs≤N) :
    parameterDegree N (single p z) := by
  intro q hq
  rw [toRealSeq_single]
  have hne : q≠p := by intro e; subst q; omega
  simp [hne]

theorem parameterDegree_smul {N : ℕ} {f : Family} (c : ℂ)
    (hf : parameterDegree N f) : parameterDegree N (c • f) := by
  intro p hp
  rw [toRealSeq_smul,Pi.smul_apply,hf p hp,smul_zero]

theorem parameterDegree_add {N : ℕ} {f g : Family}
    (hf : parameterDegree N f) (hg : parameterDegree N g) : parameterDegree N (f+g) := by
  intro p hp
  rw [toRealSeq_add,Pi.add_apply,hf p hp,hg p hp,add_zero]

theorem parameterDegree_sub {N : ℕ} {f g : Family}
    (hf : parameterDegree N f) (hg : parameterDegree N g) : parameterDegree N (f-g) := by
  intro p hp
  rw [toRealSeq_sub,Pi.sub_apply,hf p hp,hg p hp,sub_zero]

theorem parameterDegree_neg {N : ℕ} {f : Family}
    (hf : parameterDegree N f) : parameterDegree N (-f) := by
  intro p hp
  rw [toRealSeq_neg,Pi.neg_apply,hf p hp,neg_zero]

theorem parameterDegree_mul {N M : ℕ} {f g : Family}
    (hf : parameterDegree N f) (hg : parameterDegree M g) : parameterDegree (N+M) (f*g) := by
  intro p hp
  rw [toRealSeq_mul_tsum]
  have hz (i : ℤ×ℤ) : toRealSeq f (p-i)*toRealSeq g i=0 := by
    by_cases hi : M < i.2.natAbs
    · rw [hg i hi,mul_zero]
    · have ht : p.2.natAbs ≤ (p.2-i.2).natAbs+i.2.natAbs := by
        calc
          _ = ((p.2-i.2)+i.2).natAbs := by rw [sub_add_cancel]
          _ ≤ _ := Int.natAbs_add_le _ _
      have hi' : N < (p-i).2.natAbs := by
        change N < (p.2-i.2).natAbs
        omega
      rw [hf _ hi',zero_mul]
  simp only [hz,tsum_zero]

theorem parameterDegree_pow {N : ℕ} {f : Family}
    (hf : parameterDegree N f) (m : ℕ) : parameterDegree (N*m) (f^m) := by
  induction m with
  | zero => simpa using parameterDegree_one 0
  | succ m ih =>
    rw [pow_succ,Nat.mul_succ]
    exact parameterDegree_mul ih hf

theorem parameterDegree_diag {N : ℕ} {f : Family} (hf : parameterDegree N f)
    (d : ℤ×ℤ→ℂ) (C : ℝ) (h : ∀ p, ‖d p‖≤C) : parameterDegree N (diagCLM d C h f) := by
  intro p hp
  rw [toRealSeq_diagCLM,hf p hp,mul_zero]

theorem parameterDegree_shift {N : ℕ} {f : Family} (hf : parameterDegree N f) (s : ℝ) :
    parameterDegree N (timeShift s f) :=
  parameterDegree_diag hf _ _ _

theorem parameterDegree_delta {N : ℕ} {f : Family} (hf : parameterDegree N f) (s : ℝ) :
    parameterDegree N (delta s f) :=
  parameterDegree_sub hf (parameterDegree_shift hf _)

theorem parameterDegree_reflect {N : ℕ} {f : Family} (hf : parameterDegree N f) :
    parameterDegree N (timeReflect f) := by
  intro p hp
  rw [timeReflect_coeff]
  exact hf (-p.1,p.2) hp

theorem parameterDegree_atTimeZero {N : ℕ} {f : Family} (hf : parameterDegree N f) :
    parameterDegree N (atTimeZero f) := by
  intro p hp
  unfold atTimeZero timeZero
  rw [liftAlgHom_apply,liftCLM_apply]
  let C : Parameters→L[ℂ]ℂ :=
    (coeffCLM p).comp (embSnd timeWeight parameterWeight).toContinuousLinearMap
  change C (∑' q : ℤ×ℤ, toRealSeq f q • single q.2 (1:ℂ))=0
  have hS : Summable (fun q : ℤ×ℤ => toRealSeq f q • (single q.2 (1:ℂ):Parameters)) :=
    liftCLM_summable (fun q : ℤ×ℤ => (single q.2 (1:ℂ):Parameters)) (C := 1) (by
      intro q
      rw [norm_single, norm_one, one_mul, WeightedScalar.fiberTrivialization_weight,
        WeightedScalar.fiberTrivialization_weight]
      simp only [parameterWeight,unitWeight,prodWeight,one_mul,mul_one]
      exact (one_le_pow₀ (Fact.out : (1:ℝ)≤(sourceWeight:ℝ)) (n := q.1.natAbs))) f
  rw [C.map_tsum hS]
  have hr (q : ℤ×ℤ) : C (toRealSeq f q • single q.2 (1:ℂ))=0 := by
    rw [map_smul]
    by_cases h : p=(0,q.2)
    · have hq : N < q.2.natAbs := by
        rw [h] at hp
        exact hp
      rw [hf q hq,zero_smul]
    · have hz : C (single q.2 (1:ℂ))=0 := by
        change toRealSeq (embSnd timeWeight parameterWeight (single q.2 (1:ℂ))) p=0
        rw [embSnd_single,toRealSeq_single]
        simp [h]
      rw [hz,smul_zero]
  simp only [hr,tsum_zero]

theorem parameterDegree_omega : parameterDegree 1 RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega := by
  unfold RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega
  exact parameterDegree_sub (parameterDegree_smul _ (parameterDegree_one _))
    (parameterDegree_smul _ (parameterDegree_add
      (parameterDegree_single _ _ _ (by decide)) (parameterDegree_single _ _ _ (by decide))))

theorem parameterDegree_regenerated (j : Fin 10) : parameterDegree 20 (regenerated j) := by
  intro p hp
  rw [regenerated_coeff]
  have h : ¬indexed 70 20 p := by
    intro h
    exact hp.not_ge ((indexed_iff_abs _ _ _).mp h).2
  simp [h]

theorem parameterDegree_insert (f : FourierL1 sourceWeight) :
    parameterDegree 0 (insertConstant f) := by
  rintro ⟨k,n⟩ hn
  change toRealSeq (embFst timeWeight parameterWeight f) (k,n)=0
  rw [toRealSeq_embFst]
  by_cases h : n=0
  · subst n
    simp at hn
  · simp [h]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
