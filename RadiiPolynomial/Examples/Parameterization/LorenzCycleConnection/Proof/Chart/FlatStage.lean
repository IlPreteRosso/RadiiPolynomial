import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.LayerField

import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.SymbolAction

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The indexed weighted Fourier carrier and the three-component
sum-norm view have exactly the same coefficients and norm. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open RadiiPolynomial.Parameterization.HomologicalInverse
open scoped ENNReal

def flatWeight (ν : PosReal) (p : Fin 3×ℤ) : ℝ := (ν:ℝ)^p.2.natAbs
instance (ν : PosReal) : PosWeight (flatWeight ν) := ⟨fun _p=>pow_pos ν.coe_pos _⟩

abbrev FlatStage (ν : PosReal) :=
  lpOneAlg (Fin 3×ℤ) (WeightedScalar ℂ (flatWeight ν))

private theorem flat_MEM (ν : PosReal) (x : Stage ν) :
    WeightedLp.MemL1v (flatWeight ν) (fun p => coeff x p.1 p.2) := by
  change Summable (fun p : Fin 3×ℤ => ‖coeff x p.1 p.2‖ * flatWeight ν p)
  let f := fun p : Fin 3×ℤ => ‖coeff x p.1 p.2‖ * flatWeight ν p
  change Summable f
  have hf (p : Fin 3×ℤ) : 0≤f p :=
    mul_nonneg (norm_nonneg _) (pow_nonneg ν.coe_pos.le _)
  apply (summable_prod_of_nonneg hf).mpr
  refine ⟨fun i=>?_,Summable.of_finite⟩
  have hs := summable_norm (x i)
  refine hs.congr fun k=> ?_
  rw [norm_eq_abs_toReal_mul_weight,geomFiberZ_weight]
  rfl

def flatten (ν : PosReal) (x : Stage ν) : FlatStage ν :=
  WeightedLp.ofRaw (fun p => coeff x p.1 p.2) (flat_MEM ν x)

@[simp] theorem flatten_coeff (ν : PosReal) (x : Stage ν) (i : Fin 3) (k : ℤ) :
    toRealSeq (flatten ν x) (i,k)=coeff x i k := rfl

private theorem slice_MEM (ν : PosReal) (x : FlatStage ν) (i : Fin 3) :
    WeightedLp.MemL1v (fun k : ℤ=>(ν:ℝ)^k.natAbs) (fun k=>toRealSeq x (i,k)) := by
  have hinj : Function.Injective (fun k : ℤ=>(i,k)) := fun k l h=>congrArg Prod.snd h
  refine ((summable_norm x).comp_injective hinj).congr fun k=> ?_
  rw [Function.comp_apply,norm_eq_abs_toReal_mul_weight,WeightedScalar.fiberTrivialization_weight]
  rfl

def unflatten (ν : PosReal) (x : FlatStage ν) : Stage ν :=
  WithLp.toLp 1 (fun i => WeightedLp.ofRaw (fun k=>toRealSeq x (i,k)) (slice_MEM ν x i))

@[simp] theorem unflatten_coeff (ν : PosReal) (x : FlatStage ν) (i : Fin 3) (k : ℤ) :
    coeff (unflatten ν x) i k=toRealSeq x (i,k) := rfl

theorem stage_ext {ν : PosReal} {x y : Stage ν} (h : ∀ i k, coeff x i k=coeff y i k) : x=y := by
  apply (PiLp.continuousLinearEquiv 1 ℂ (fun _ : Fin 3=>Layer ν)).injective
  funext i
  exact ext_toRealSeq (funext (h i))

private theorem norm_flatten (ν : PosReal) (x : Stage ν) : ‖flatten ν x‖=‖x‖ := by
  rw [norm_eq_tsum,stage_norm ν]
  have he : (∑' m : Fin 3×ℤ, ‖(flatten ν x) m‖) =
      ∑' p : Fin 3×ℤ, ‖coeff x p.1 p.2‖*flatWeight ν p := by
    apply tsum_congr
    rintro ⟨i,k⟩
    rw [norm_eq_abs_toReal_mul_weight,WeightedScalar.fiberTrivialization_weight,flatten_coeff]
  rw [he]
  have hs := flat_MEM ν x
  change Summable (fun p : Fin 3×ℤ=>‖coeff x p.1 p.2‖*flatWeight ν p) at hs
  rw [hs.tsum_prod,tsum_fintype]
  apply Finset.sum_congr rfl
  intro i hi
  rw [norm_eq_tsum]
  apply tsum_congr
  intro k
  rw [norm_eq_abs_toReal_mul_weight,geomFiberZ_weight]
  rfl

def flatEquiv (ν : PosReal) : Stage ν ≃ₗᵢ[ℂ] FlatStage ν where
  toFun := flatten ν
  invFun := unflatten ν
  left_inv := fun x=>stage_ext (fun i k=> by rw [unflatten_coeff,flatten_coeff])
  right_inv := fun x=>ext_toRealSeq (by funext p; rcases p with ⟨i,k⟩; rw [flatten_coeff,unflatten_coeff])
  map_add' := by
    intro x y
    apply ext_toRealSeq
    funext p
    rcases p with ⟨i,k⟩
    rw [flatten_coeff,toRealSeq_add,Pi.add_apply,flatten_coeff,flatten_coeff]
    simp [coeff,PiLp.add_apply,toRealSeq_add,Pi.add_apply]
  map_smul' := by
    intro r x
    apply ext_toRealSeq
    funext p
    rcases p with ⟨i,k⟩
    rw [flatten_coeff,toRealSeq_smul,Pi.smul_apply,flatten_coeff]
    simp [coeff,PiLp.smul_apply,toRealSeq_smul,Pi.smul_apply]
  norm_map' := norm_flatten ν

@[simp] theorem flatEquiv_apply_coeff (ν : PosReal) (x : Stage ν) (i : Fin 3) (k : ℤ) :
    toRealSeq (flatEquiv ν x) (i,k)=coeff x i k := rfl

@[simp] theorem flatEquiv_symm_coeff (ν : PosReal) (x : FlatStage ν) (i : Fin 3) (k : ℤ) :
    coeff ((flatEquiv ν).symm x) i k=toRealSeq x (i,k) := rfl

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
