import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Analytic

/-! The real reflection-fixed coefficient algebra used by continuation.
Its nonlinear operations follow from index automorphisms and coefficient
conjugation. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped ComplexConjugate

def spatialAxis : Grid ≃+ Grid where
  toFun i := (-i.1,i.2)
  invFun i := (-i.1,i.2)
  left_inv i := by simp
  right_inv i := by simp
  map_add' i j := by simp [Prod.fst_add,Prod.snd_add,add_comm]

def parameterAxis₁ : Grid ≃+ Grid where
  toFun i := (i.1,-i.2.1,i.2.2)
  invFun i := (i.1,-i.2.1,i.2.2)
  left_inv i := by simp
  right_inv i := by simp
  map_add' i j := by simp [Prod.fst_add,Prod.snd_add,add_comm]

def parameterAxis₂ : Grid ≃+ Grid where
  toFun i := (i.1,i.2.1,-i.2.2)
  invFun i := (i.1,i.2.1,-i.2.2)
  left_inv i := by simp
  right_inv i := by simp
  map_add' i j := by simp [Prod.fst_add,Prod.snd_add,add_comm]

def axisAction (e : Grid ≃+ Grid) : Family →A[ℂ] Family :=
  autMap e fun _ => by simp [WeightedScalar.fiberTrivialization_weight,unitWeight]

theorem axisAction_atom (e : Grid ≃+ Grid) (n : Grid) :
    axisAction e (familyAtom n) = familyAtom (e n) :=
  autMap_single _ _ _

theorem axisAction_coeff (e : Grid ≃+ Grid) (x : Family) (k : Grid) :
    toRealSeq (axisAction e x) k = toRealSeq x (e.symm k) := by
  let c : Family →L[ℂ] ℂ := coeffCLM k
  have h := (hasSum_single_mapCLM (axisAction e).toContinuousLinearMap x).mapL c
  change c (axisAction e x) = _
  refine h.unique ?_
  convert hasSum_ite_eq (e.symm k) (toRealSeq x (e.symm k)) using 1
  funext n
  simp only [ContinuousAlgHom.coe_toContinuousLinearMap]
  rw [single_smul,map_smul,axisAction_atom,map_smul,coeffCLM_apply,toRealSeq_single,smul_eq_mul]
  by_cases hn : n = e.symm k
  · rw [ite_eq_left (by rw [hn,AddEquiv.apply_symm_apply]),ite_eq_left hn,mul_one,hn]
  · have he : k≠e n := by
      intro he
      apply hn
      simpa using congrArg e.symm he.symm
    rw [ite_eq_right he,ite_eq_right hn,mul_zero]

private theorem axis_fixed_iff (e : Grid ≃+ Grid) (x : Family) :
    axisAction e x = x ↔ ∀ n, toRealSeq x (e.symm n) = toRealSeq x n := by
  constructor
  · intro h n
    rw [← axisAction_coeff, h]
  · intro h
    exact ext_toRealSeq (funext fun n => (axisAction_coeff e x n).trans (h n))

def realConj : Family →+* Family := coeffConjRingHom

private theorem realConj_coeff (x : Family) (n : Grid) :
    toRealSeq (realConj x) n = conj (toRealSeq x n) :=
  toRealSeq_coeffConj _ _

theorem real_fixed_iff (x : Family) :
    realConj x = x ↔ ∀ n, (toRealSeq x n).im = 0 := by
  constructor
  · intro h n
    have he := congrArg (fun y : Family => (toRealSeq y n).im) h
    rw [realConj_coeff,Complex.conj_im] at he
    linarith
  · intro h
    apply ext_toRealSeq
    funext n
    rw [realConj_coeff]
    apply Complex.ext
    · simp
    · simp [h n]

theorem cosine_iff_fixed (x : Family) :
    CosineFamily x ↔ axisAction spatialAxis x = x ∧
      axisAction parameterAxis₁ x = x ∧ axisAction parameterAxis₂ x = x ∧ realConj x = x := by
  rw [axis_fixed_iff,axis_fixed_iff,axis_fixed_iff,real_fixed_iff]
  constructor
  · intro h
    exact ⟨h.spatial,h.param₁,h.param₂,h.real⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨h₁,h₂,h₃,h₄⟩

theorem CosineFamily.one : CosineFamily (1:Family) := by
  rw [cosine_iff_fixed]
  simp only [map_one,eq_self,and_self]

theorem CosineFamily.add {x y : Family} (hx : CosineFamily x) (hy : CosineFamily y) :
    CosineFamily (x+y) := by
  rw [cosine_iff_fixed] at hx hy ⊢
  simp only [map_add,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2,hy.1,hy.2.1,hy.2.2.1,hy.2.2.2,eq_self,and_self]

theorem CosineFamily.sub {x y : Family} (hx : CosineFamily x) (hy : CosineFamily y) :
    CosineFamily (x-y) := by
  rw [cosine_iff_fixed] at hx hy ⊢
  simp only [map_sub,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2,hy.1,hy.2.1,hy.2.2.1,hy.2.2.2,eq_self,and_self]

theorem CosineFamily.mul {x y : Family} (hx : CosineFamily x) (hy : CosineFamily y) :
    CosineFamily (x*y) := by
  rw [cosine_iff_fixed] at hx hy ⊢
  simp only [map_mul,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2,hy.1,hy.2.1,hy.2.2.1,hy.2.2.2,eq_self,and_self]

theorem CosineFamily.pow {x : Family} (hx : CosineFamily x) (n : ℕ) :
    CosineFamily (x^n) := by
  rw [cosine_iff_fixed] at hx ⊢
  simp only [map_pow,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2,eq_self,and_self]

theorem CosineFamily.real_smul {x : Family} (hx : CosineFamily x) (r : ℝ) :
    CosineFamily ((r:ℂ) • x) := by
  constructor
  · intro n
    rw [toRealSeq_smul,Pi.smul_apply,hx.spatial]
    rfl
  · intro n
    rw [toRealSeq_smul,Pi.smul_apply,hx.param₁]
    rfl
  · intro n
    rw [toRealSeq_smul,Pi.smul_apply,hx.param₂]
    rfl
  · intro n
    rw [toRealSeq_smul,Pi.smul_apply,smul_eq_mul,Complex.mul_im,
      Complex.ofReal_im,hx.real,mul_zero,zero_mul,add_zero]

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
