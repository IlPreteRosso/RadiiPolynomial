import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.StageLift

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.LayerField

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.NormMeasures

/-! The archived cycle layer determines the exact signed
multiplication matrix for the homological linearization. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier Finset
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
open RadiiPolynomial.Parameterization.HomologicalInverse

def centerLayer (o : Label) : Stage chartNu := layerSlice (centerState o) 0

theorem zero_level_center (o : Label) (i : Fin 3) (k : ℤ) :
    coeff (centerLayer o) i k=((fieldAt (center o) 0 i.val k:GI):ℂ)/(scale:ℂ) := by
  rw [centerLayer,coeff_layerSlice]
  by_cases hk : k.natAbs≤100
  · let j : Fin dim := ⟨key i.val (k+100).toNat,by have hi := i.isLt;unfold key dim;omega⟩
    have hj : indexOf (.mode 0 i k)=some j := by
      simp [indexOf,hk,j,key,dim,sourceIndex]
    rw [←slot_index hj, center_head_coeff]
    simp [fieldAt,hk,j,key,sourceIndex,i.isLt,coord]
  · rw [center_tail_coeff _ _ (index_none_mode.mpr (lt_of_not_ge hk))]
    simp [fieldAt,hk]

private theorem delta_one (k : ℤ) :
    toRealSeq (1:Layer chartNu) k = if k=0 then 1 else 0 := by
  rw [toRealSeq_one_fun]
  by_cases hk : k=0 <;> simp [DiscreteConvolution.addDelta,hk]

private theorem coeff_layer_scalar (r : ℂ) (k : ℤ) :
    toRealSeq (algebraMap ℂ (Layer chartNu) r) k = if k=0 then r else 0 := by
  simp only [Algebra.algebraMap_eq_smul_one,toRealSeq_smul,Pi.smul_apply,smul_eq_mul,delta_one]
  split_ifs <;> simp

private theorem const10 : (10:Layer chartNu)=algebraMap ℂ (Layer chartNu) 10 := by rw [map_ofNat]
private theorem const28 : (28:Layer chartNu)=algebraMap ℂ (Layer chartNu) 28 := by rw [map_ofNat]

theorem opNumerator_rows (o : Label) (i j : Fin 3) (k : ℤ) :
    -toRealSeq (linearizationMatrix chartNu (centerLayer o) i j) k =
      ((opNumerator (center o) i.val j.val k:GI):ℂ)/((3:ℂ)*(scale:ℂ)) := by
  have hs : (scale:ℂ)≠0 := by norm_num [RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle.scale]
  have hz (i : Fin 3) : toRealSeq (centerLayer o i) k=
      ((fieldAt (center o) 0 i.val k:GI):ℂ)/(scale:ℂ) := zero_level_center o i k
  have h0 : ((⟨0,0⟩:GI):ℂ)=0 := GaussianInt.toComplex.map_zero
  fin_cases i <;> fin_cases j <;>
    simp [linearizationMatrix,opNumerator,const10,const28,coeff_layer_scalar,
      toRealSeq_sub,Pi.sub_apply,toRealSeq_neg,Pi.neg_apply,
      toRealSeq_smul,Pi.smul_apply,smul_eq_mul,hz,DiscreteConvolution.addDelta] <;>
    (try split_ifs) <;> simp_all [] <;>
    (try field_simp [hs]) <;>
    (try simp [GaussianInt.toComplex_def',map_ofNat,toRealSeq_zero]) <;> ring_nf <;> exact Or.inl trivial

theorem opNumerator_far (o : Label) (i j : Fin 3) (k : ℤ) (hk : 100<k.natAbs) :
    opNumerator (center o) i.val j.val k=0 := by
  have h0 : k≠0 := by intro h;subst k;simp at hk
  fin_cases i <;> fin_cases j <;> simp [opNumerator,fieldAt,h0,not_le.mpr hk] <;> rfl

theorem matrix_entry_far (o : Label) (i j : Fin 3) (k : ℤ) (hk : 100<k.natAbs) :
    toRealSeq (linearizationMatrix chartNu (centerLayer o) i j) k=0 := by
  have h:=opNumerator_rows o i j k
  rw [opNumerator_far o i j k hk,map_zero,zero_div,neg_eq_zero] at h
  exact h

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
