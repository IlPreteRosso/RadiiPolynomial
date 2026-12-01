import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ParameterDegree
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FibreRestriction

/-! The actual returned step of a degree-20 state has parameter degree
at most 140, even if its time coefficients have infinite support. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.ContinuationTail
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial RadiiPolynomial.lpOneAlg
open RadiiPolynomial.Examples.Marchal
open scoped BigOperators Matrix

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩
theorem parameterDegree_lower (x : RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.State)
    (h : ∀ j, parameterDegree 20 (x j)) (j : Fin 10) :
    parameterDegree 120 (lowerOrder x j) := by
  let W := (x 9)^3
  let d := delta 1
  have hW : parameterDegree 60 W := parameterDegree_pow (h 9) 3
  have hd (s : ℝ) (i : Fin 10) : parameterDegree 20 (delta s (x i)) :=
    parameterDegree_delta (h i) s
  have hGr (i : Fin 10) : parameterDegree 120 (W*d (x i)+timeReflect W*delta 2 (x i)) :=
    parameterDegree_mono (parameterDegree_add (parameterDegree_mul hW (hd 1 i))
      (parameterDegree_mul (parameterDegree_reflect hW) (hd 2 i))) (by decide)
  have hVel (a b : Fin 10) : parameterDegree 60 (d (x a)*d (x b)) :=
    parameterDegree_mono (parameterDegree_mul (hd 1 a) (hd 1 b)) (by decide)
  have hPos (i : Fin 10) : parameterDegree 60 (d (x i)^2) :=
    parameterDegree_mono (parameterDegree_pow (hd 1 i) 2) (by decide)
  have hDist : parameterDegree 60 (d (x 3)^2+d (x 4)^2+x 0*d (x 5)^2) :=
    parameterDegree_add (parameterDegree_add (hPos 3) (hPos 4))
      (parameterDegree_mul (h 0) (parameterDegree_pow (hd 1 5) 2))
  have hRad : parameterDegree 120 (atTimeZero ((x 9)^2*
      (d (x 3)^2+d (x 4)^2+x 0*d (x 5)^2))-1) :=
    parameterDegree_sub
      (parameterDegree_mono (parameterDegree_atTimeZero
        (parameterDegree_mul (parameterDegree_pow (h 9) 2) hDist)) (by decide))
      (parameterDegree_one _)
  have hQuad (i : Fin 10) : parameterDegree 120 (RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega^2*x i) :=
    parameterDegree_mono
      (parameterDegree_mul (parameterDegree_pow parameterDegree_omega 2) (h i)) (by decide)
  have hLin (i : Fin 10) : parameterDegree 120 (2*RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega*x i) :=
    parameterDegree_mono
      (parameterDegree_mul (parameterDegree_mul (by
          rw [show (2:Family)=1+1 by norm_num]; exact parameterDegree_add
            (parameterDegree_one 0) (parameterDegree_one 0))
        parameterDegree_omega) (h i)) (by decide)
  have hwV : parameterDegree 120 (W*(d (x 3)*d (x 6)+d (x 4)*d (x 7)+
      x 0*d (x 5)*d (x 8))) :=
    parameterDegree_mul hW
      (parameterDegree_add (parameterDegree_add (hVel 3 6) (hVel 4 7))
        (parameterDegree_mul (parameterDegree_mul (h 0) (hd 1 5)) (hd 1 8)))
  have h' (i : Fin 10) : parameterDegree 120 (x i) :=
    parameterDegree_mono (h i) (by decide)
  fin_cases j
  · exact parameterDegree_sub (parameterDegree_atTimeZero (h' 5)) (parameterDegree_one _)
  · exact parameterDegree_diag (h' 3) _ _ _
  · exact hRad
  · exact parameterDegree_add (parameterDegree_add (parameterDegree_sub (h' 1) (hQuad 3))
      (hLin 7)) (hGr 3)
  · exact parameterDegree_add (parameterDegree_sub (parameterDegree_neg (hQuad 4))
      (hLin 6)) (hGr 4)
  · exact hGr 5
  · exact parameterDegree_neg (h' 6)
  · exact parameterDegree_neg (h' 7)
  · exact parameterDegree_neg (h' 8)
  · exact parameterDegree_add (h' 2) hwV

theorem parameterDegree_boundedRaw (x : Ambient) (h : ∀ j, parameterDegree 20 (x j))
    (j : Fin 10) : parameterDegree 120 (boundedRaw x j) := by
  change parameterDegree 120 (truncateDerivative x j+ lowerWords exactDelta x j)
  rw [exactLowerWords]
  apply parameterDegree_add _ (parameterDegree_lower (fun j => x j) h j)
  have hd (i : Fin 10) : parameterDegree 120 (finiteDeriv (x i)) :=
    parameterDegree_mono (parameterDegree_diag (h i) _ _ _) (by decide)
  fin_cases j
  · exact parameterDegree_zero _
  · exact parameterDegree_zero _
  · exact parameterDegree_zero _
  · exact hd 6
  · exact hd 7
  · exact hd 8
  · exact hd 3
  · exact hd 4
  · exact hd 5
  · exact hd 9

def headDegree (N : ℕ) (f : Parameters) : Prop := ∀ n : ℤ, N<n.natAbs → toRealSeq f n=0

theorem headDegree_compress (x : Ambient) (N : ℕ) (h : ∀ j, parameterDegree N (x j))
    (i : Fin activeRows) : headDegree N (compress x i) := by
  intro n hn
  rw [compress_projection,extractLane_coeff]
  have h1 : toRealSeq (x (headRow i).1) ((headRow i).2,n)=0 := h _ _ hn
  have h2 : toRealSeq (x (headRow i).1) (-((headRow i).2),n)=0 := h _ _ hn
  rw [h1,h2]
  split_ifs <;> simp

theorem headDegree_archived (i j : Fin activeRows) : headDegree 20 (archivedMatrix i j) := by
  intro n hn
  unfold archivedMatrix exactParamEntry
  rw [toRealSeq_smul,Pi.smul_apply]
  let e (k : ℕ) : Parameters :=
    let a := exactMatCoeff i j ((k:ℤ)-20)
    single ((k:ℤ)-20) ((a.1:ℂ)+Complex.I*(a.2:ℂ))
  change (weightRatio i j:ℂ) •
    coeffCLM n (∑ k ∈ Finset.range 41, e k) = 0
  rw [map_sum]
  suffices h : (∑ k ∈ Finset.range 41, coeffCLM n (e k))=0 by
    rw [h,smul_zero]
  apply Finset.sum_eq_zero
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hnk : n≠(k:ℤ)-20 := by
    intro h
    rw [h] at hn
    omega
  change toRealSeq (single ((k:ℤ)-20) _ : Parameters) n=0
  rw [toRealSeq_single]
  simp [hnk]

theorem headDegree_archivedHeadApply (x : Head) (N : ℕ)
    (h : ∀ i, headDegree N (x i)) (i : Fin activeRows) :
    headDegree (20+N) (archivedHeadApply x i) := by
  intro n hn
  change coeffCLM n (∑ j, archivedMatrix i j*x j)=0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  change toRealSeq (archivedMatrix i j*x j) n=0
  rw [toRealSeq_mul_tsum]
  have hz (k : ℤ) : toRealSeq (archivedMatrix i j) (n-k)*toRealSeq (x j) k=0 := by
    by_cases hk : N<k.natAbs
    · rw [h j k hk,mul_zero]
    · have ht : n.natAbs≤(n-k).natAbs+k.natAbs := by
        calc
          _ = ((n-k)+k).natAbs := by rw [sub_add_cancel]
          _ ≤ _ := Int.natAbs_add_le _ _
      rw [headDegree_archived i j (n-k) (by omega),zero_mul]
  simp only [hz,tsum_zero]

theorem parameterDegree_expand (x : Head) (N : ℕ)
    (h : ∀ i, headDegree N (x i)) (j : Fin 10) : parameterDegree N (expand x j) := by
  intro p hp
  unfold expand
  rw [sum_apply]
  change ((coeffCLM p).comp (PiLp.proj (𝕜 := ℂ) 1 (fun _ : Fin 10 => Family) j))
    (∑ i, expandCol i (x i))=0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  change toRealSeq (expandCol i (x i) j) p=0
  unfold expandCol
  by_cases hj : j=(headRow i).1
  · subst j
    simp only [ContinuousLinearMap.comp_apply,injectL_apply,PiLp.single_eq_same,
      smul_apply,toRealSeq_smul,Pi.smul_apply]
    unfold laneInsert
    dsimp only
    split_ifs <;> simp only [add_apply,smul_apply,toRealSeq_add,toRealSeq_smul,
      Pi.add_apply,Pi.smul_apply,timeInsert_coeff,h i p.2 hp,ite_self,smul_zero,add_zero]
  · simp [hj,toRealSeq_zero]

theorem parameterDegree_return (x : Ambient) (N : ℕ)
    (h : ∀ j, parameterDegree N (x j)) (j : Fin 10) :
    parameterDegree (20+N) (sourceReturn x j) := by
  have hR : sourceReturn x=expand (archivedHeadApply (compress x))+actualTail x := by
    simpa only [archivedHeadApply,archivedHeadLinear,Matrix.mulVecLin_apply] using sourceReturn_readback x
  rw [hR]
  change parameterDegree (20+N) (expand (archivedHeadApply (compress x)) j+actualTail x j)
  apply parameterDegree_add (parameterDegree_expand _ _
    (headDegree_archivedHeadApply _ _ (headDegree_compress x N h)) j)
  rw [actualTail_at]
  split_ifs
  · exact parameterDegree_mono (parameterDegree_diag (h _) _ _ _) (by omega)
  · exact parameterDegree_zero _

theorem parameterDegree_step (x : Ambient) (h : ∀ j, parameterDegree 20 (x j))
    (j : Fin 10) : parameterDegree 140 (stepAmbient x j) := by
  change parameterDegree 140 ((if j.val<3 then 0 else highProject (x j))+sourceReturn (boundedRaw x) j)
  apply parameterDegree_add _ (parameterDegree_return _ _ (parameterDegree_boundedRaw x h) j)
  split_ifs
  · exact parameterDegree_zero _
  · exact parameterDegree_mono (parameterDegree_diag (h _) _ _ _) (by decide)

theorem parameterDegree_centredLift (θ : ℝ) (y : Fibre) (hy : hasFibreMarks y) (j : Fin 10) :
    parameterDegree 20 ((centredLift θ y hy).val j) := by
  exact parameterDegree_add (parameterDegree_regenerated j)
    (parameterDegree_mono (parameterDegree_insert _) (by decide))

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
