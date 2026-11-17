import RadiiPolynomial.Applications.BBM.Residual
import RadiiPolynomial.Applications.BBM.Operators
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.ProductSlice

/-!
# The BBM member in Taylor time: data and the source certificate

The BBM equation `u_t + u_x + u u_x - u_xxt = 0` on the circle with `u(0, θ) = cos θ`, in the
fixed-point form `a = b + K (a + a * a / 2)` of `Applications/BBM` on the product carrier
`l1Product ℂ (k ↦ ν^|k|) (n ↦ ρ^n)` (first index: Fourier modes `k : ℤ`; second index: Taylor
time `n : ℕ`, normalized time `τ / T`). Data: `ν = 11/10`, `ρ = 1`, final time `T = 1/5`,
radius `r = 1/4`.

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
* The source certificate `existsUnique_zero_T`: exactly one zero of `BBM.residual KT bT` in
  `closedBall bT (1/4)`, one call of `BBM.existsUnique_zero_residual_self` at `κ = 1/10`
  (the radii inequality checked by `nlinarith` from `‖bT‖ ≤ 11/10`).
* The certified zero `xT` with `xT_mem` and `residual_xT`, and its time slice in physical time
  `UT τ = geomSlice _ rhoT (τ / (1/5)) xT`.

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

/-! ### The Taylor member and its certificate -/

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

/-- **The source certificate**: `BBM.residual KT bT` has exactly one zero in
`closedBall bT (1/4)` (`‖KT‖ ≤ 1/10`, `‖bT‖ ≤ 11/10`). -/
theorem existsUnique_zero_T :
    ∃! a, a ∈ closedBall bT (1 / 4) ∧ BBM.residual KT bT a = 0 := by
  have hb := norm_bT_le
  have h0 := norm_nonneg bT
  refine BBM.existsUnique_zero_residual_self norm_KT_le (by norm_num) ?_
  nlinarith [mul_le_mul hb hb h0 (by norm_num)]

/-- The certified zero. -/
def xT : XT := existsUnique_zero_T.exists.choose

/-- The certified zero lies in `closedBall bT (1/4)`. -/
theorem xT_mem : xT ∈ closedBall bT (1 / 4) := existsUnique_zero_T.exists.choose_spec.1

/-- The certified zero is a zero of `BBM.residual KT bT`. -/
theorem residual_xT : BBM.residual KT bT xT = 0 := existsUnique_zero_T.exists.choose_spec.2

/-- The time slice of the certified zero in physical time,
`UT τ = geomSlice _ rhoT (τ / (1/5)) xT`. -/
def UT (τ : ℝ) : FB :=
  lpOneAlg.geomSlice (fun k : ℤ => (nuB : ℝ) ^ k.natAbs) rhoT (τ / (1 / 5)) xT

end BBMDilation

end RadiiPolynomial

end
