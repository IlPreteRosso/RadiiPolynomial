import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.FiniteLayer

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.WeakStage

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ShiftedReturn

/-! A sampled finite inverse and a nonzero diagonal Fourier tail
produce a genuine strong return from the weak residual space. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial RadiiPolynomial.lpOneAlg Finset

def atKey (j : Key) : Fin 3×ℤ := (⟨j.val%3,Nat.mod_lt _ (by decide)⟩,mode j.val)

theorem atKey_supported (j : Key) : (atKey j).2.natAbs≤100 := by
  have hj : j.val/3<201 := by omega
  change (((j.val/3:ℕ):ℤ)-100).natAbs≤100
  omega

theorem atKey_injective : Function.Injective atKey := by
  intro a b h
  have h1 := congrArg (fun p : Fin 3×ℤ=>p.1.val) h
  have h2 := congrArg Prod.snd h
  change a.val%3=b.val%3 at h1
  change (((a.val/3:ℕ):ℤ)-100)=(((b.val/3:ℕ):ℤ)-100) at h2
  exact Fin.ext (by omega)

def flatHead (p : Fin 3×ℤ) : Option Key :=
  if h : p.2.natAbs≤100 then some ⟨key p.1.val (p.2+100).toNat,by
    have hi:=p.1.isLt
    unfold key
    omega⟩ else none

@[simp] theorem flatHead_atKey (j : Key) : flatHead (atKey j)=some j := by
  rw [flatHead,dite_eq_left (atKey_supported _),Option.some.injEq]
  apply Fin.ext
  change key (j.val%3) ((mode j.val)+100).toNat=j.val
  unfold mode key
  omega

theorem atKey_flatHead {p : Fin 3×ℤ} {j : Key} (h : flatHead p=some j) : atKey j=p := by
  have hp : p.2.natAbs≤100 := by
    by_contra hp
    simp [flatHead,hp] at h
  have hj : j.val=key p.1.val (p.2+100).toNat := by simpa [flatHead,hp,Fin.ext_iff] using h.symm
  rcases p with ⟨i,k⟩
  have hi:=i.isLt
  unfold atKey
  apply Prod.ext
  · apply Fin.ext
    dsimp [key] at *
    omega
  · dsimp [mode,key] at *
    omega

def pullHead (ν : PosReal) (w : (Fin 3×ℤ)→ℝ) [PosWeight w] :
    lpOneAlg (Fin 3×ℤ) (WeightedScalar ℂ w)→L[ℂ] FiniteLayer ν :=
  ∑ j : Key, (coeffCLM (atKey j)).smulRight (single j 1)

theorem pullHead_coeff (ν : PosReal) (w : (Fin 3×ℤ)→ℝ) [PosWeight w]
    (y : lpOneAlg (Fin 3×ℤ) (WeightedScalar ℂ w)) (j : Key) :
    toRealSeq (pullHead ν w y) j=toRealSeq y (atKey j) := by
  simp [pullHead,_root_.sum_apply,toRealSeq_finset_sum,toRealSeq_smul,toRealSeq_single]

def pushHead (ν : PosReal) : FiniteLayer ν→L[ℂ]FlatStage ν :=
  ∑ j : Key, (coeffCLM j).smulRight (single (atKey j) 1)

theorem pushHead_coeff (ν : PosReal) (y : FiniteLayer ν) (p : Fin 3×ℤ) :
    toRealSeq (pushHead ν y) p = ((flatHead p).map (toRealSeq y)).getD 0 := by
  cases h : flatHead p with
  | none =>
    have hn (j : Key) : p≠atKey j := by
      intro h';rw [h',flatHead_atKey] at h;contradiction
    simp [pushHead,_root_.sum_apply,toRealSeq_finset_sum,toRealSeq_smul,toRealSeq_single,hn]
  | some j =>
    have hj := atKey_flatHead h
    subst p
    simp only [pushHead,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,coeffCLM_apply,toRealSeq_finset_sum,
      toRealSeq_smul,Pi.smul_apply,smul_eq_mul,toRealSeq_single,atKey_injective.eq_iff,
      Option.map_some,Option.getD_some,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

def diagonalAtom (ν : PosReal) (d : (Fin 3×ℤ)→ℂ) (p : Fin 3×ℤ) : FlatStage ν :=
  single p (if flatHead p=none then d p else 0)

def returnedTail (ν : PosReal) (d : (Fin 3×ℤ)→ℂ) (D : ℝ)
    (hD : ∀ p, ‖diagonalAtom ν d p‖≤D*weakWeight ν p) :
    WeakStage ν→L[ℂ] FlatStage ν :=
  liftCLM (diagonalAtom ν d) D (fun p=>by
    rw [WeightedScalar.fiberTrivialization_weight]
    exact hD p)

theorem returnedTail_coeff (ν : PosReal) (d : (Fin 3×ℤ)→ℂ) (D : ℝ)
    (hD : ∀ p, ‖diagonalAtom ν d p‖≤D*weakWeight ν p)
    (x : WeakStage ν) (p : Fin 3×ℤ) :
    toRealSeq (returnedTail ν d D hD x) p=
      (if flatHead p=none then d p else 0)*toRealSeq x p := by
  have h : (coeffCLM p).comp (returnedTail ν d D hD) =
      (if flatHead p=none then d p else 0) • (coeffCLM p) := by
    apply continuousLinearMap_ext
    intro j
    simp only [ContinuousLinearMap.comp_apply,returnedTail,liftCLM_single,coeffCLM_apply,
      diagonalAtom,_root_.smul_apply,smul_eq_mul,toRealSeq_single]
    by_cases he : p=j
    · subst j
      simp only [one_smul,toRealSeq_single,ite_true,mul_one]
    · simp only [one_smul,toRealSeq_single,ite_eq_right he,mul_zero]
  exact DFunLike.congr_fun h x

def weakPreconditioner (ν : PosReal) (A : Matrix Key Key ℂ)
    (d : (Fin 3×ℤ)→ℂ) (D : ℝ) (hD : ∀ p, ‖diagonalAtom ν d p‖≤D*weakWeight ν p) :
    WeakStage ν→L[ℂ] FlatStage ν :=
  (pushHead ν).comp ((matCLM ν A).comp (pullHead ν (weakWeight ν)))+
    returnedTail ν d D hD

set_option maxRecDepth 8192 in
theorem weakPreconditioner_injective (ν : PosReal) (A : Matrix Key Key ℂ)
    (d : (Fin 3×ℤ)→ℂ) (D : ℝ) (hD : ∀ p, ‖diagonalAtom ν d p‖≤D*weakWeight ν p)
    (hA : Function.Injective (matCLM ν A))
    (hd : ∀ p, flatHead p=none → d p≠0) :
    Function.Injective (weakPreconditioner ν A d D hD) := by
  let C := weakPreconditioner ν A d D hD
  apply (injective_iff_map_eq_zero C).2
  intro x hx
  have hr (p : Fin 3×ℤ) := congrArg (fun y : FlatStage ν=>toRealSeq y p) hx
  simp only [C,weakPreconditioner,_root_.add_apply,toRealSeq_add,Pi.add_apply,ContinuousLinearMap.comp_apply,
    pushHead_coeff,returnedTail_coeff,toRealSeq_zero,Pi.zero_apply] at hr
  apply ext_toRealSeq
  funext p
  cases he : flatHead p with
  | none =>
    have h := hr p
    simp [he,hd p he] at h
    simpa only [toRealSeq_zero,Pi.zero_apply] using h
  | some j =>
    have hp := atKey_flatHead he
    rw [←hp,←pullHead_coeff ν (weakWeight ν)]
    have hf : matCLM ν A (pullHead ν (weakWeight ν) x)=0 := by
      apply ext_toRealSeq
      funext i
      have A := hr (atKey i)
      rw [flatHead_atKey, Option.map_some,Option.getD_some] at A
      have hI : ¬(some i : Option Key)=none := by simp
      simpa only [ite_eq_right hI,zero_mul,add_zero,toRealSeq_zero,Pi.zero_apply] using A
    have hz := hA (hf.trans (map_zero _).symm)
    rw [hz,toRealSeq_zero,Pi.zero_apply,toRealSeq_zero,Pi.zero_apply]

theorem sampled_return_of_weak_preconditioner (ν : PosReal) (ω ell : ℝ) (n : ℕ)
    (B : Stage ν→L[ℂ]Stage ν) (P : WeakStage ν→L[ℂ]Stage ν) (hP : Function.Injective P)
    (p q : ℝ) (hp : ‖P.comp (forcingWeak ν)‖≤p)
    (hq : ‖1-P.comp (weakHomological ν ω ell n B)‖≤q) (hq' : q<1) :
    ∃ R : Stage ν→L[ℂ]Stage ν, ‖R‖≤p/(1-q) ∧
      ∀ x f, HomologicalEq ω ell n B x f ↔ x=R f := by
  apply return_of_small_defect hp hq hq'
  intro x f
  rw [weakHomological_eq_iff ν]
  exact hP.eq_iff.symm

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
