import RadiiPolynomial.Examples.Parameterization.HomologicalInverse

import RadiiPolynomial.Core.Theorem

import Mathlib.Analysis.Normed.Lp.PiLp

/-! The high Taylor orders use the diagonal return and the Neumann
series on the strong Fourier carrier. The raw derivative is used
only through coefficient identities. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart

open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped ENNReal BigOperators
open RadiiPolynomial.Parameterization.HomologicalInverse

abbrev Stage (ν : PosReal) := PiLp 1 (fun _ : Fin 3 => Layer ν)

theorem stage_norm (ν : PosReal) (x : Stage ν) : ‖x‖=∑ i : Fin 3, ‖x i‖ := by
  rw [PiLp.norm_eq_sum (by norm_num : 0<(1:ℝ≥0∞).toReal)]
  norm_num

def coeff {ν : PosReal} (x : Stage ν) (i : Fin 3) (k : ℤ) : ℂ := toRealSeq (x i) k

def denominator (ω ell : ℝ) (n : ℕ) (k : ℤ) : ℂ :=
  Complex.I * ω * k + n * ell

private theorem den_eq (ω ell : ℝ) (n : ℕ) (k : ℤ) :
    den (-ω) (-(ell:ℂ)) (-(ell:ℂ)) (n,0) k=denominator ω ell n k := by
  simp [den,denominator]

def scalarInverse (ν : PosReal) (ω ell : ℝ) {n : ℕ}
    (hn : 0<n) (hRate : ell≠0) : Layer ν →L[ℂ] Layer ν :=
  layerOp ν (-ω) (l1:=-(ell:ℂ)) (l2:=-(ell:ℂ)) (R:=-ell)
    (by simp) (by simp) (neg_ne_zero.mpr hRate) (n,0) (by omega)

theorem scalarInverse_norm (ν : PosReal) (ω ell : ℝ) {n : ℕ}
    (hn : 0<n) (hRate : ell≠0) :
    ‖scalarInverse ν ω ell hn hRate‖ ≤ 1/((n:ℝ)*|ell|) := by
  simpa only [scalarInverse,Prod.fst,Prod.snd,Nat.cast_zero,add_zero,abs_neg] using
    norm_layerOp_le ν (-ω) (l1:=-(ell:ℂ)) (l2:=-(ell:ℂ)) (R:=-ell)
      (by simp) (by simp) (neg_ne_zero.mpr hRate) (n,0) (by omega)

theorem scalarInverse_rows (ν : PosReal) (ω ell : ℝ) {n : ℕ}
    (hn : 0<n) (hRate : ell≠0) (x : Layer ν) (k : ℤ) :
    denominator ω ell n k * toRealSeq (scalarInverse ν ω ell hn hRate x) k=toRealSeq x k := by
  rw [←den_eq]
  exact den_mul_toRealSeq_layerOp ν (-ω) (l1:=-(ell:ℂ)) (l2:=-(ell:ℂ)) (R:=-ell)
    (by simp) (by simp) (neg_ne_zero.mpr hRate) (n,0) (by omega) x k

theorem denominator_ne_zero (ω ell : ℝ) {n : ℕ} (hn : 0<n) (hRate : ell≠0) (k : ℤ) :
    denominator ω ell n k≠0 := by
  rw [←den_eq]
  exact den_ne_zero (-ω) (l1:=-(ell:ℂ)) (l2:=-(ell:ℂ)) (R:=-ell)
    (by simp) (by simp) (neg_ne_zero.mpr hRate) (n,0) (by omega) k

private def stageEquiv (ν : PosReal) : Stage ν ≃L[ℂ] (Fin 3→Layer ν) :=
  PiLp.continuousLinearEquiv 1 ℂ (fun _ : Fin 3 => Layer ν)

def componentMap (ν : PosReal) (T : Layer ν →L[ℂ] Layer ν) : Stage ν →L[ℂ] Stage ν :=
  (stageEquiv ν).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i => T.comp (ContinuousLinearMap.proj i)).comp
      (stageEquiv ν).toContinuousLinearMap)

@[simp] theorem componentMap_apply (ν : PosReal) (T : Layer ν →L[ℂ] Layer ν)
    (x : Stage ν) (i : Fin 3) : componentMap ν T x i=T (x i) := rfl

theorem componentMap_norm_le (ν : PosReal) (T : Layer ν →L[ℂ] Layer ν) (C : ℝ)
    (hC : 0≤C) (hT : ‖T‖≤C) : ‖componentMap ν T‖≤C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  rw [stage_norm ν,stage_norm ν,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [componentMap_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hT (norm_nonneg _))

def diagonalInverse (ν : PosReal) (ω ell : ℝ) {n : ℕ} (hn : 0<n) (hRate : ell≠0) :
    Stage ν →L[ℂ] Stage ν := componentMap ν (scalarInverse ν ω ell hn hRate)

theorem diagonalInverse_norm (ν : PosReal) (ω ell : ℝ) {n : ℕ} (hn : 0<n) (hRate : ell≠0) :
    ‖diagonalInverse ν ω ell hn hRate‖≤1/((n:ℝ)*|ell|) :=
  componentMap_norm_le _ _ _ (by positivity) (scalarInverse_norm ν ω ell hn hRate)

theorem diagonalInverse_rows (ν : PosReal) (ω ell : ℝ) {n : ℕ} (hn : 0<n) (hRate : ell≠0)
    (x : Stage ν) (i : Fin 3) (k : ℤ) :
    denominator ω ell n k * coeff (diagonalInverse ν ω ell hn hRate x) i k=coeff x i k := by
  simp only [coeff,diagonalInverse,componentMap_apply]
  exact scalarInverse_rows ν ω ell hn hRate (x i) k

def HomologicalEq {ν : PosReal} (ω ell : ℝ) (n : ℕ) (B : Stage ν →L[ℂ] Stage ν)
    (x f : Stage ν) : Prop :=
  ∀ (i : Fin 3) (k : ℤ), denominator ω ell n k*coeff x i k-coeff (B x) i k=coeff f i k

/-- The large-order operator is bounded on the strong Fourier forcing
space. Its norm is the reciprocal gap between the diagonal real part
and the bounded multiplication by the linearization at the cycle. -/
theorem large_return (ν : PosReal) (ω ell : ℝ) {n : ℕ} (hn : 0<n) (hRate : ell≠0)
    (B : Stage ν→L[ℂ] Stage ν) (hgap : ‖B‖ < (n:ℝ)*|ell|) :
    ∃ T : Stage ν→L[ℂ] Stage ν,
      ‖T‖≤1/((n:ℝ)*|ell|-‖B‖) ∧
      ∀ x f : Stage ν, HomologicalEq ω ell n B x f ↔ x=T f := by
  let d := (n:ℝ)*|ell|
  let A := diagonalInverse ν ω ell hn hRate
  let K := A.comp B
  let M := (1 : Stage ν→L[ℂ] Stage ν)-K
  have hd : 0<d := (norm_nonneg B).trans_lt hgap
  have hA : ‖A‖≤1/d := diagonalInverse_norm _ _ _ _ _
  have hK : ‖K‖ ≤ (1/d)*‖B‖ :=
    (ContinuousLinearMap.opNorm_comp_le A B).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hK' : ‖K‖<1 := by
    apply hK.trans_lt
    rw [one_div_mul_eq_div,div_lt_one hd]
    exact hgap
  obtain ⟨u,hu⟩ := isUnit_one_sub_of_norm_lt_one hK'
  have hu' : (u:Stage ν→L[ℂ] Stage ν)=M := hu
  let T := u.inv.comp A
  have hT (f : Stage ν) : M (T f)=A f := by
    have h : M*T=A := by
      rw [←hu',show T=u.inv*A from rfl,←mul_assoc,u.val_inv,one_mul]
    exact congrArg (fun F : Stage ν→L[ℂ] Stage ν => F f) h
  have hiff (x f : Stage ν) : HomologicalEq ω ell n B x f ↔ M x=A f := by
    have hrow (i : Fin 3) (k : ℤ) : denominator ω ell n k*coeff (M x) i k =
        denominator ω ell n k*coeff x i k-coeff (B x) i k := by
      change denominator ω ell n k * coeff (x-A (B x)) i k = _
      have he : coeff (x-A (B x)) i k = coeff x i k-coeff (A (B x)) i k := by
        simp [coeff,PiLp.sub_apply,toRealSeq_sub,Pi.sub_apply]
      rw [he,mul_sub,diagonalInverse_rows ν ω ell hn hRate (B x) i k]
    constructor
    · intro h
      apply (PiLp.continuousLinearEquiv 1 ℂ (fun _ : Fin 3 => Layer ν)).injective
      funext i
      apply ext_toRealSeq
      funext k
      have h0 := denominator_ne_zero ω ell hn hRate k
      apply mul_left_cancel₀ h0
      change denominator ω ell n k*coeff (M x) i k = denominator ω ell n k*coeff (A f) i k
      rw [hrow,diagonalInverse_rows ν ω ell hn hRate f i k]
      exact h i k
    · intro h i k
      rw [←hrow,h,diagonalInverse_rows ν ω ell hn hRate f i k]
  refine ⟨T,?_ ,fun x f => (hiff x f).trans ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro f
    have hf : T f=A f+K (T f) := by
      apply sub_eq_iff_eq_add.mp
      exact hT f
    have hg : ‖T f‖≤(1/d)*‖f‖+(1/d)*‖B‖*‖T f‖ := by
      conv_lhs => rw [hf]
      exact (norm_add_le _ _).trans (add_le_add
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))))
    rw [one_div,inv_mul_eq_div,inv_mul_eq_div,←mul_div_right_comm,←add_div] at hg
    have he := (le_div_iff₀ hd).mp hg
    rw [one_div_mul_eq_div]
    apply (le_div_iff₀ (sub_pos.mpr hgap)).mpr
    nlinarith only [he]
  · constructor
    · intro h
      have hEq : M x=M (T f) := h.trans (hT f).symm
      rw [←hu'] at hEq
      exact (ContinuousLinearEquiv.unitsEquiv ℂ (Stage ν) u).injective hEq
    · intro h
      rw [h,hT]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
