import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.CosineClosure
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.RegeneratedMap

/-! The actual chart coefficients and constant-cutoff operators preserve
the reflection-fixed real algebra. -/

noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
open RadiiPolynomial RadiiPolynomial.lpOneAlg

private theorem pair_axis (e : Grid ≃+ Grid) (i : Grid) (h : e i=i ∨ e i=-i) :
    axisAction e (familyAtom i + familyAtom (-i)) = familyAtom i + familyAtom (-i) := by
  rw [map_add,axisAction_atom,axisAction_atom,map_neg]
  rcases h with h | h
  · rw [h]
  · rw [h,neg_neg,add_comm]

private theorem pair_cosine (i : Grid)
    (h₁ : spatialAxis i=i ∨ spatialAxis i=-i)
    (h₂ : parameterAxis₁ i=i ∨ parameterAxis₁ i=-i)
    (h₃ : parameterAxis₂ i=i ∨ parameterAxis₂ i=-i) :
    CosineFamily (familyAtom i + familyAtom (-i)) := by
  apply (cosine_iff_fixed _).mpr
  refine ⟨pair_axis _ _ h₁,pair_axis _ _ h₂,pair_axis _ _ h₃,?_⟩
  apply (real_fixed_iff _).mpr
  intro n
  rw [toRealSeq_add,Pi.add_apply,toRealSeq_single,toRealSeq_single]
  split_ifs <;> simp

theorem gen₁_cosine : CosineFamily gen₁ := by
  have h := (pair_cosine (0,1,0) (by decide) (by decide) (by decide)).real_smul (1/2)
  rw [gen₁]
  have he : (((1/2:ℝ):ℂ)) = (1/2:ℂ) := by norm_num
  have hn : -((0,1,0):Grid) = (0,-1,0) := by decide
  simpa only [he,hn] using h

theorem gen₂_cosine : CosineFamily gen₂ := by
  have h := (pair_cosine (0,0,1) (by decide) (by decide) (by decide)).real_smul (1/2)
  rw [gen₂]
  have he : (((1/2:ℝ):ℂ)) = (1/2:ℂ) := by norm_num
  have hn : -((0,0,1):Grid) = (0,0,-1) := by decide
  simpa only [he,hn] using h

theorem chartC_cosine : CosineFamily chartC := by
  have h := gen₂_cosine.real_smul (1/10)
  rw [chartC]
  have he : (((1/10:ℝ):ℂ)) = (1/10:ℂ) := by norm_num
  simpa only [he] using h

theorem chartBeta_cosine : CosineFamily chartBeta := by
  have h41 : CosineFamily (41:Family) := by
    apply (cosine_iff_fixed _).mpr
    simp only [map_ofNat,eq_self,and_self]
  have hL := (CosineFamily.one.add gen₁_cosine)
  have hR := (CosineFamily.one.sub (gen₂_cosine.pow 2))
  have h := h41.sub ((hL.mul hR).real_smul (3/4))
  rw [chartBeta]
  have he : (((3/4:ℝ):ℂ)) = (3/4:ℂ) := by norm_num
  simpa only [he] using h

theorem diag_cosine (b : Grid → ℂ) (C : ℝ) (hb : ∀ n, ‖b n‖≤C)
    (h₁ : ∀ n, b (-n.1,n.2)=b n)
    (h₂ : ∀ n, b (n.1,-n.2.1,n.2.2)=b n)
    (h₃ : ∀ n, b (n.1,n.2.1,-n.2.2)=b n)
    (hR : ∀ n, (b n).im = 0) {x : Family} (hx : CosineFamily x) :
    CosineFamily (diagCLM b C hb x) := by
  constructor
  · intro n
    simp only [toRealSeq_diagCLM,h₁,hx.spatial]
  · intro n
    simp only [toRealSeq_diagCLM,h₂,hx.param₁]
  · intro n
    simp only [toRealSeq_diagCLM,h₃,hx.param₂]
  · intro n
    simp only [toRealSeq_diagCLM,Complex.mul_im,hR,hx.real,mul_zero,zero_mul,add_zero]

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
