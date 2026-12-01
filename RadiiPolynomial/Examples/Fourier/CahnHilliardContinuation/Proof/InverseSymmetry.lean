import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.SnapAtoms
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.CosineConstruction

/-! The actual decoded inverse preserves the three reflections and
coefficient reality. The head uses signed table entries and parameter
multiplication. The tail uses a real, spatially even diagonal. -/

noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open RadiiPolynomial RadiiPolynomial.lpOneAlg

private def sameAbs (a b : Grid) : Prop :=
  a.1.natAbs=b.1.natAbs ∧ a.2.1.natAbs=b.2.1.natAbs ∧ a.2.2.natAbs=b.2.2.natAbs

private theorem sameAbs_mem_modeBox (a b : Grid) (h : sameAbs a b) :
    a ∈ modeBox ↔ b ∈ modeBox := by
  simp only [modeBox,Finset.mem_product,Finset.mem_Icc]
  have ha (k : ℤ) (n : ℕ) : ((-(n:ℤ) ≤ k) ∧ k≤(n:ℤ)) ↔ k.natAbs ≤ n := by
    rw [← abs_le,Int.abs_eq_natAbs]
    exact_mod_cast (Iff.rfl : k.natAbs≤n ↔ k.natAbs≤n)
  have h20 (k : ℤ) : (-20 ≤ k ∧ k≤20) ↔ k.natAbs≤20 := by
    simpa only [Nat.cast_ofNat] using ha k 20
  have h24 (k : ℤ) : (-24 ≤ k ∧ k≤24) ↔ k.natAbs≤24 := by
    simpa only [Nat.cast_ofNat] using ha k 24
  rw [h20,h24,h24,h20,h24,h24,h.1,h.2.1,h.2.2]

set_option maxRecDepth 2048 in
private theorem inverseColumn_axis_fixed (e : Grid≃+Grid) (hAbs : ∀ p, sameAbs (e p) p)
    (j : ℕ) : axisAction e (inverseFiniteColumn j) = inverseFiniteColumn j := by
  apply ext_toRealSeq
  funext p
  have h : sameAbs (e.symm p) p := by
    have he := hAbs (e.symm p)
    rw [AddEquiv.apply_symm_apply] at he
    exact ⟨he.1.symm,he.2.1.symm,he.2.2.symm⟩
  rw [axisAction_coeff,originalInverseColumn_coeff,originalInverseColumn_coeff]
  simp only [sameAbs_mem_modeBox _ _ h,h.1,h.2.1,h.2.2]

private theorem lapRescale_natAbs {a b : ℤ} (h : a.natAbs=b.natAbs) :
    lapRescale a=lapRescale b := by
  obtain h | h := Int.natAbs_eq_natAbs_iff.mp h
  · rw [h]
  · rw [h]
    simp [lapRescale,lap,neg_eq_zero,pow_two,mul_comm]

set_option maxRecDepth 2048 in
theorem inverse_axis_commutes (e : Grid≃+Grid)
    (hAbs : ∀ p, sameAbs (e p) p)
    (hParam : ∀ p : Grid, e (0,p.2)=(0,(e p).2)) :
    (axisAction e).toContinuousLinearMap.comp regeneratedInverse =
      regeneratedInverse.comp (axisAction e).toContinuousLinearMap := by
  apply continuousLinearMap_ext
  intro p
  simp only [ContinuousLinearMap.comp_apply,ContinuousAlgHom.coe_toContinuousLinearMap,axisAction_atom]
  have ha := (hAbs p).1
  by_cases hp : p.1.natAbs≤20
  · have h' : (e p).1.natAbs≤20 := by simpa only [ha] using hp
    rw [originalInverse_atom, originalInverse_atom,ite_eq_left hp,ite_eq_left h', ha,
      map_mul,inverseColumn_axis_fixed e hAbs,axisAction_atom,hParam]
  · have h' : 20 < (e p).1.natAbs := by omega
    rw [originalInverse_atom, originalInverse_atom,ite_eq_right hp,ite_eq_right (not_le_of_gt h'), map_smul,
      axisAction_atom,lapRescale_natAbs ha]

private theorem axisWeight_spatial (p : Grid) : sameAbs (spatialAxis p) p := by
  simp [sameAbs,spatialAxis]
private theorem axisWeight_p₁ (p : Grid) : sameAbs (parameterAxis₁ p) p := by
  simp [sameAbs,parameterAxis₁]
private theorem axisWeight_p₂ (p : Grid) : sameAbs (parameterAxis₂ p) p := by
  simp [sameAbs,parameterAxis₂]

private theorem inverse_atom_real (p n : Grid) :
    (toRealSeq (regeneratedInverse (familyAtom p)) n).im = 0 := by
  by_cases h : p.1.natAbs≤20
  · rw [originalInverse_atom,ite_eq_left h,toRealSeq_mul_single,mul_one,originalInverseColumn_coeff]
    split <;> simp
  · rw [originalInverse_atom,ite_eq_right h,toRealSeq_smul,Pi.smul_apply,smul_eq_mul,toRealSeq_single]
    have hn : p.1≠0 := by intro hp; simp [hp] at h
    rw [lapRescale,ite_eq_right hn,lap,←Complex.ofReal_inv]
    by_cases hh : n=p
    · rw [ite_eq_left hh,mul_one,Complex.ofReal_im]
    · rw [ite_eq_right hh,mul_zero,Complex.zero_im]

private theorem inverse_preserves_reality (x : Family) (h : CosineFamily x) (n : Grid) :
    (toRealSeq (regeneratedInverse x) n).im = 0 := by
  let c : Family →L[ℂ] ℂ := coeffCLM n
  have hs₀ := (hasSum_single_mapCLM regeneratedInverse x).mapL c
  have hs := hs₀.mapL Complex.imCLM
  change Complex.imCLM (c (regeneratedInverse x)) = _
  rw [← hs.tsum_eq]
  have hi (p : Grid) : Complex.imCLM (c (regeneratedInverse (single p (toRealSeq x p)))) = 0 := by
    rw [single_smul,map_smul,map_smul,coeffCLM_apply,smul_eq_mul,Complex.imCLM_apply,
      Complex.mul_im,h.real,inverse_atom_real]
    simp
  simp_rw [hi,tsum_zero]

theorem regeneratedInverse_cosine {x : Family} (h : CosineFamily x) :
    CosineFamily (regeneratedInverse x) := by
  apply (cosine_iff_fixed _).mpr
  have hf := (cosine_iff_fixed x).mp h
  have comm (e : Grid≃+Grid) (hAbs : ∀ p,sameAbs (e p) p)
      (hParam : ∀ p : Grid, e (0,p.2)=(0,(e p).2))
      (he : axisAction e x=x) : axisAction e (regeneratedInverse x) = regeneratedInverse x := by
    have hc := congrArg (fun f : Family →L[ℂ] Family => f x) (inverse_axis_commutes e hAbs hParam)
    simpa only [ContinuousLinearMap.comp_apply,ContinuousAlgHom.coe_toContinuousLinearMap,he] using hc
  refine ⟨comm spatialAxis axisWeight_spatial (fun _ => rfl) hf.1,
    comm parameterAxis₁ axisWeight_p₁ (fun _ => rfl) hf.2.1,
    comm parameterAxis₂ axisWeight_p₂ (fun _ => rfl) hf.2.2.1,
    (real_fixed_iff _).mpr (inverse_preserves_reality x h)⟩

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
