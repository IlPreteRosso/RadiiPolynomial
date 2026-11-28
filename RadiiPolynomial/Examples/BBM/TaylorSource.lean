import RadiiPolynomial.Applications.BBM.Residual
import RadiiPolynomial.Applications.BBM.Operators
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.ProductSlice
import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Compatibility.WeightedL1Iso
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ProductCarrier

/-!
# The BBM member in Taylor time: data and the source certificate

The BBM equation `u_t + u_x + u u_x - u_xxt = 0` on the circle with `u(0, θ) = cos θ`, in the
fixed-point form `a = b + K (a + a * a / 2)` of `Applications/BBM` on the product carrier
`l1Product ℂ (k ↦ ν^|k|) (n ↦ ρ^n)` (first index: Fourier modes `k : ℤ`; second index: Taylor
time `n : ℕ`, normalized time `τ / T`). Data: `ν = 11/10`, `ρ = 1`, final time `T = 1/5`,
radius `r = 1/4`; the computed defect also places the zero in the ball of radius `1/5`.

Contents (namespace `RadiiPolynomial.BBMDilation`):

* The datum `gF ν = (1/2) • (e₁ + e₋₁)` (the coefficients of `cos θ`) for every `ν > 0`, with
  `norm_gF_le` (`‖gF ν‖ ≤ ν`).
* The shared Fourier datum, used by both time expansions (the Taylor member here and the
  transported zero of `Examples/BBM/Dilation`): `nuB = 11/10` with `factNuB : Fact (1 ≤ nuB)`,
  the Fourier factor `FB = ℓ¹_{ν^|k|}(ℤ; ℂ)` at `ν = nuB` and `gB = gF nuB`.
* The Taylor member: `rhoT = 1`, the product carrier `XT` (Fourier factor `FB`), the centre
  `bT = embFst gB` with `norm_bT_le` (`‖bT‖ ≤ 11/10`, through
  `lpOneAlg.norm_embFst_le_of_norm_le`), the operator `KT = BBM.taylorOp _ rhoT (1/5)` with
  `norm_KT_le` (`‖KT‖ ≤ 1/10`, from `BBM.norm_taylorOp_le`).
* The computed defect: the flux `fluxB = gB + (1/2) gB²` (`gB_add_half_sq`; modes `-2, …, 2`
  with coefficients `1/8, 1/2, 1/4, 1/2, 1/8`), `norm_symbolOp_fluxB` (`‖D fluxB‖ = 671/1000`,
  the finite sum along `lpOneAlg.toLpₗᵢ` and `WeightedLp.norm_sum_single_one`) and
  `norm_residual_bT` (`‖BBM.residual KT bT bT‖ = 671/5000`, through
  `lpOneAlg.tensorOp_embFst_mul_embSnd`).
* The source certificate `existsUnique_zero_T`: exactly one zero of `BBM.residual KT bT` in
  `closedBall bT (1/4)`, one call of `BBM.existsUnique_zero_residual_id` at `κ = 1/10`,
  `Y₀ = 671/5000` (the radii inequality checked by `nlinarith` from `‖bT‖ ≤ 11/10`).
* The certified zero `xT` with `xT_mem` and `residual_xT`; the same certificate at radius `1/5`,
  `existsUnique_zero_T_one_fifth`, and the location `xT_mem_one_fifth`; the time slice of `xT`
  in physical time `UT τ = geomSlice _ rhoT (τ / (1/5)) xT`.

Terminal module: no library module imports it. Consumed by `Examples/BBM/Dilation`.
-/

noncomputable section

namespace RadiiPolynomial

namespace BBMDilation

open Metric

/-! ### The datum -/

section Datum

variable (ν : PosReal)

/-- The datum `gF ν = (1/2) • (e₁ + e₋₁)`, the coefficients of `cos θ`, for every `ν > 0`. -/
def gF : lpOneAlg ℤ (WeightedScalar ℂ (fun k : ℤ => (ν : ℝ) ^ k.natAbs)) :=
  (1 / 2 : ℂ) • (lpOneAlg.single 1 1 + lpOneAlg.single (-1) 1)

/-- `‖gF ν‖ ≤ ν` for every `ν > 0` (`‖e_{±1}‖ = ν`). -/
theorem norm_gF_le : ‖gF ν‖ ≤ ν := by
  have hs : ∀ k : ℤ, k.natAbs = 1 →
      ‖(lpOneAlg.single k (1 : ℂ) :
        lpOneAlg ℤ (WeightedScalar ℂ (fun k : ℤ => (ν : ℝ) ^ k.natAbs)))‖ = ν :=
    fun k hk => by
      rw [lpOneAlg.norm_single, norm_one, one_mul, WeightedScalar.fiberTrivialization_weight]
      show (ν : ℝ) ^ k.natAbs = ν
      rw [hk, pow_one]
  rw [gF, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans (le_of_eq ?_)
  rw [hs 1 rfl, hs (-1) rfl]
  ring

end Datum

/-! ### The shared Fourier datum -/

/-- `ν = 11/10` (the Fourier weight shared by the Taylor member and the transported zero). -/
def nuB : PosReal := ⟨11 / 10, by norm_num⟩

instance factNuB : Fact (1 ≤ (nuB : ℝ)) := ⟨show (1 : ℝ) ≤ 11 / 10 by norm_num⟩

/-- The Fourier factor `ℓ¹_{ν^|k|}(ℤ; ℂ)` at `ν = nuB`. -/
abbrev FB := lpOneAlg ℤ (WeightedScalar ℂ (fun k : ℤ => (nuB : ℝ) ^ k.natAbs))

/-- The datum `cos θ` in `FB`. -/
def gB : FB := gF nuB

/-! ### The Taylor member -/

/-- `ρ = 1` (the Taylor weight). -/
def rhoT : PosReal := ⟨1, one_pos⟩

/-- The product carrier `ℓ¹_{ν^|k| ρ^n}(ℤ × ℕ; ℂ)` at `ν = nuB`, `ρ = rhoT`. -/
abbrev XT := l1Product ℂ (fun k : ℤ => (nuB : ℝ) ^ k.natAbs) (fun n : ℕ => (rhoT : ℝ) ^ n)

/-- The centre `bT = ι₁ gB`. -/
def bT : XT := lpOneAlg.embFst (fun k : ℤ => (nuB : ℝ) ^ k.natAbs) (fun n : ℕ => (rhoT : ℝ) ^ n)
  gB

/-- `‖bT‖ ≤ 11/10`. -/
theorem norm_bT_le : ‖bT‖ ≤ 11 / 10 :=
  lpOneAlg.norm_embFst_le_of_norm_le _ _ (norm_gF_le nuB)

/-- The operator `KT = BBM.taylorOp _ rhoT (1/5) = (1/5) • (D ⊗ geomPrimitive rhoT)`. -/
abbrev KT : XT →L[ℂ] XT := BBM.taylorOp (fun k : ℤ => (nuB : ℝ) ^ k.natAbs) rhoT (1 / 5)

/-- `‖KT‖ ≤ 1/10`. -/
theorem norm_KT_le : ‖KT‖ ≤ 1 / 10 :=
  (BBM.norm_taylorOp_le (fun k : ℤ => (nuB : ℝ) ^ k.natAbs) rhoT (by norm_num)).trans
    (le_of_eq (show (1 / 5 : ℝ) * (1 / 2) * 1 = 1 / 10 by norm_num))

/-! ### The computed defect -/

/-- The Fourier modes `-2, …, 2` of the flux `gB + (1/2) gB²`. -/
def fluxModes : Finset ℤ := {-2, -1, 0, 1, 2}

/-- The coefficients of the flux: `1/4` at `k = 0`, `1/2` at `k = ±1`, `1/8` at `k = ±2`. -/
def fluxCoeff (k : ℤ) : ℂ := if k = 0 then 1 / 4 else if k.natAbs = 1 then 1 / 2 else 1 / 8

/-- The flux `fluxB = ∑_{|k| ≤ 2} fluxCoeff k • e_k`, the coefficients of
`cos θ + cos² θ / 2`. -/
def fluxB : FB := ∑ k ∈ fluxModes, lpOneAlg.single k (fluxCoeff k)

/-- `gB + (1/2) • gB² = fluxB`. -/
theorem gB_add_half_sq : gB + (1 / 2 : ℂ) • (gB * gB) = fluxB := by
  simp only [gB, gF, fluxB, fluxModes]
  norm_num [fluxCoeff, Finset.sum_insert, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
    lpOneAlg.single_mul_single]
  rw [lpOneAlg.single_smul (-2 : ℤ) (1 / 8 : ℂ), lpOneAlg.single_smul (-1 : ℤ) (1 / 2 : ℂ),
    lpOneAlg.single_smul (0 : ℤ) (1 / 4 : ℂ), lpOneAlg.single_smul (1 : ℤ) (1 / 2 : ℂ),
    lpOneAlg.single_smul (2 : ℤ) (1 / 8 : ℂ)]
  module

/-- `‖D fluxB‖ = 671/1000` (`‖symbol k‖ = |k|/(1 + k²)`, weight `(11/10)^|k|`): the finite sum
along the isometry `lpOneAlg.toLpₗᵢ` and `WeightedLp.norm_sum_single_one`. -/
theorem norm_symbolOp_fluxB :
    ‖BBM.symbolOp (fun k : ℤ => (nuB : ℝ) ^ k.natAbs) fluxB‖ = 671 / 1000 := by
  rw [BBM.symbolOp, fluxB, map_sum]
  simp_rw [lpOneAlg.diagCLM_single]
  rw [← (lpOneAlg.toLpₗᵢ ℂ (M := ℤ)
      (E := WeightedScalar ℂ (fun k : ℤ => (nuB : ℝ) ^ k.natAbs))).norm_map, map_sum]
  refine (WeightedLp.norm_sum_single_one
    (E := WeightedScalar ℂ (fun k : ℤ => (nuB : ℝ) ^ k.natAbs)) fluxModes
    (fun k => BBM.symbol k * fluxCoeff k)).trans ?_
  norm_num [fluxModes, fluxCoeff, BBM.norm_symbol, WeightedScalar.fiberTrivialization_weight,
    nuB, PosReal.toReal]

/-- **The computed defect**: `‖BBM.residual KT bT bT‖ = (1/5) ‖D fluxB‖ ‖e₁‖ = 671/5000`. -/
theorem norm_residual_bT : ‖BBM.residual KT bT bT‖ = 671 / 5000 := by
  have hf : bT + (1 / 2 : ℂ) • (bT * bT) = lpOneAlg.embFst (fun k : ℤ => (nuB : ℝ) ^ k.natAbs)
      (fun n : ℕ => (rhoT : ℝ) ^ n) fluxB := by
    rw [← gB_add_half_sq]
    simp [bT, map_add, map_smul, map_mul]
  have hten := lpOneAlg.tensorOp_embFst_mul_embSnd (fun k : ℤ => (nuB : ℝ) ^ k.natAbs)
    (fun n : ℕ => (rhoT : ℝ) ^ n) (BBM.symbolOp _) (lpOneAlg.geomPrimitive rhoT) fluxB 1
  rw [map_one, mul_one] at hten
  rw [BBM.residual, sub_self, zero_sub, norm_neg, hf]
  change ‖((1 / 5 : ℝ) : ℂ) • lpOneAlg.tensorOp _ _ (BBM.symbolOp _) (lpOneAlg.geomPrimitive rhoT)
    (lpOneAlg.embFst _ _ fluxB)‖ = _
  rw [hten, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
    lpOneAlg.norm_embFst_mul_embSnd, lpOneAlg.geomPrimitive_one, lpOneAlg.norm_single, norm_one,
    one_mul, WeightedScalar.fiberTrivialization_weight, norm_symbolOp_fluxB]
  norm_num [rhoT, PosReal.toReal]

/-! ### The certificate -/

/-- **The source certificate**: `BBM.residual KT bT` has exactly one zero in
`closedBall bT (1/4)` (`‖KT‖ ≤ 1/10`, `‖BBM.residual KT bT bT‖ = 671/5000`,
`‖bT‖ ≤ 11/10`). -/
theorem existsUnique_zero_T :
    ∃! a, a ∈ closedBall bT (1 / 4) ∧ BBM.residual KT bT a = 0 :=
  BBM.existsUnique_zero_residual_id norm_KT_le (by norm_num) norm_residual_bT.le
    (by nlinarith [norm_bT_le])

/-- The certified zero. -/
def xT : XT := existsUnique_zero_T.exists.choose

/-- The certified zero lies in `closedBall bT (1/4)`. -/
theorem xT_mem : xT ∈ closedBall bT (1 / 4) := existsUnique_zero_T.exists.choose_spec.1

/-- The certified zero is a zero of `BBM.residual KT bT`. -/
theorem residual_xT : BBM.residual KT bT xT = 0 := existsUnique_zero_T.exists.choose_spec.2

/-- The same certificate at radius `1/5`: `BBM.residual KT bT` has exactly one zero in
`closedBall bT (1/5)`. -/
theorem existsUnique_zero_T_one_fifth :
    ∃! a, a ∈ closedBall bT (1 / 5) ∧ BBM.residual KT bT a = 0 :=
  BBM.existsUnique_zero_residual_id norm_KT_le (by norm_num) norm_residual_bT.le
    (by nlinarith [norm_bT_le])

/-- The certified zero lies in `closedBall bT (1/5)` (uniqueness in `closedBall bT (1/4)`). -/
theorem xT_mem_one_fifth : xT ∈ closedBall bT (1 / 5) := by
  obtain ⟨a, ⟨ha, ha0⟩, -⟩ := existsUnique_zero_T_one_fifth
  rw [existsUnique_zero_T.unique ⟨xT_mem, residual_xT⟩
    ⟨closedBall_subset_closedBall (by norm_num) ha, ha0⟩]
  exact ha

/-- The time slice of the certified zero in physical time,
`UT τ = geomSlice _ rhoT (τ / (1/5)) xT`. -/
def UT (τ : ℝ) : FB :=
  lpOneAlg.geomSlice (fun k : ℤ => (nuB : ℝ) ^ k.natAbs) rhoT (τ / (1 / 5)) xT

end BBMDilation

end RadiiPolynomial

end
