import RadiiPolynomial.Applications.IVP.Chebyshev.Operator
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.OneSided

/-!
# Finite-block defects on the Chebyshev state

For a stored matrix `D`, `defectCheb_apply D` restricts the components of
`XCheb ν L` with `l1Chebyshev.OneSided.restr`, applies the finite block to
their coefficients, and returns them with `l1Chebyshev.natEmbed`. Its entries
at negative modes vanish. The bundled map `composedApproxCheb D` sends
`h` to `h − defectCheb_apply D h`. The finite-block row bound yields
`composedApproxCheb_Z₀`.
-/

open scoped BigOperators Topology NNReal ENNReal
open RadiiPolynomial ChebyshevIVP

noncomputable section

namespace ChebyshevIVP

variable {ν : PosReal} {L N : ℕ} [NeZero L] [Fact (1 ≤ (ν : ℝ))]

/-! ## Coefficient extraction from XCheb -/

/-- Extract ℕ-indexed coefficients from XCheb as SystemCoeff. -/
def toCoeffCheb (h : XCheb ν L) : SystemCoeff L :=
  fun l n => l1Chebyshev.toSeq (h l) (↑n : ℤ)

/-! ## Defect on XCheb -/

/-- The defect applied to XCheb: the finite block action (`D.actionFinite` on `toCoeff`, rebuilt by `ofCoeff`)
of the restricted components `l1Chebyshev.OneSided.restr (h j)`, re-embedded by
`l1Chebyshev.natEmbed`. -/
def defectCheb_apply (D : SystemBlockDiagData L N) (h : XCheb ν L) : XCheb ν L := fun l =>
  l1Chebyshev.natEmbed
    (ofCoeff (ν := ν) (D.actionFinite (toCoeff fun j => l1Chebyshev.OneSided.restr (h j)))
      (fun l => D.actionFinite_mem (toCoeff fun j => l1Chebyshev.OneSided.restr (h j)) l) l)

omit [NeZero L] in
/-- The restricted components have the ℕ-coefficients of `h`. -/
private lemma toCoeff_restr (h : XCheb ν L) :
    toCoeff (ν := ν) (fun j => l1Chebyshev.OneSided.restr (h j)) = toCoeffCheb h :=
  funext₂ fun j k => l1Chebyshev.OneSided.restr_toSeq (h j) k

/-! ### Coefficient faces of the defect -/

omit [NeZero L] in
/-- The defect on the nonnegative modes: the finite block action on the ℕ-coefficients. -/
theorem defectCheb_apply_toSeq_natCast (D : SystemBlockDiagData L N) (h : XCheb ν L)
    (l : Fin L) (n : ℕ) :
    l1Chebyshev.toSeq (defectCheb_apply D h l) (n : ℤ) = D.actionFinite (toCoeffCheb h) l n := by
  rw [defectCheb_apply, l1Chebyshev.natEmbed_toSeq_natCast]
  change toCoeff (ofCoeff (ν := ν) _ _) l n = _
  rw [toCoeff_ofCoeff, toCoeff_restr]

omit [NeZero L] in
/-- The defect vanishes on the negative modes. -/
theorem defectCheb_apply_toSeq_negSucc (D : SystemBlockDiagData L N) (h : XCheb ν L)
    (l : Fin L) (m : ℕ) :
    l1Chebyshev.toSeq (defectCheb_apply D h l) (Int.negSucc m) = 0 := by
  rw [defectCheb_apply, l1Chebyshev.natEmbed_toSeq_negSucc]

/-! ### Linearity -/

omit [NeZero L] in
lemma defectCheb_apply_add (D : SystemBlockDiagData L N) (h₁ h₂ : XCheb ν L) :
    defectCheb_apply D (h₁ + h₂) = defectCheb_apply D h₁ + defectCheb_apply D h₂ := by
  have hc : toCoeffCheb (h₁ + h₂) = fun l n => toCoeffCheb h₁ l n + toCoeffCheb h₂ l n :=
    funext₂ fun l n => l1Chebyshev.toSeq_add (h₁ l) (h₂ l) n
  refine funext fun l => l1Chebyshev.ext_natCast_negSucc (fun n => ?_) (fun m => ?_)
  · rw [Pi.add_apply, l1Chebyshev.toSeq_add, defectCheb_apply_toSeq_natCast,
      defectCheb_apply_toSeq_natCast, defectCheb_apply_toSeq_natCast, hc]
    exact congr_fun (congr_fun (SystemBlockDiagData.actionFinite_add D _ _) l) n
  · rw [Pi.add_apply, l1Chebyshev.toSeq_add, defectCheb_apply_toSeq_negSucc,
      defectCheb_apply_toSeq_negSucc, defectCheb_apply_toSeq_negSucc, add_zero]

omit [NeZero L] in
lemma defectCheb_apply_smul (D : SystemBlockDiagData L N) (r : ℝ) (h : XCheb ν L) :
    defectCheb_apply D (r • h) = r • defectCheb_apply D h := by
  have hc : toCoeffCheb (r • h) = fun l n => r * toCoeffCheb h l n :=
    funext₂ fun l n => l1Chebyshev.toSeq_smul r (h l) n
  refine funext fun l => l1Chebyshev.ext_natCast_negSucc (fun n => ?_) (fun m => ?_)
  · rw [Pi.smul_apply, l1Chebyshev.toSeq_smul, defectCheb_apply_toSeq_natCast,
      defectCheb_apply_toSeq_natCast, hc]
    exact congr_fun (congr_fun (SystemBlockDiagData.actionFinite_smul D r _) l) n
  · rw [Pi.smul_apply, l1Chebyshev.toSeq_smul, defectCheb_apply_toSeq_negSucc,
      defectCheb_apply_toSeq_negSucc, mul_zero]

/-! ### Norm bound -/

/-- Norm bound: `‖defectCheb(D, h)‖ ≤ finiteBlockMatrixNorm(D.finBlock) * ‖h‖`, from
`SystemBlockDiagData.actionFinite_component_norm_le_row` through the contractive restriction and the isometric
embedding. -/
lemma defectCheb_norm_le (D : SystemBlockDiagData L N) (h : XCheb ν L) :
    ‖defectCheb_apply D h‖ ≤ finiteBlockMatrixNorm ν D.finBlock * ‖h‖ := by
  have hr : ‖(fun j => l1Chebyshev.OneSided.restr (h j) : XL1 ν L)‖ ≤ ‖h‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg h)).2 fun j =>
      (l1Chebyshev.OneSided.norm_restr_le (h j)).trans (norm_le_pi_norm h j)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (finiteBlockMatrixNorm_nonneg (ν := ν) _)
    (norm_nonneg _))).2 fun l => ?_
  rw [defectCheb_apply, l1Chebyshev.norm_natEmbed]
  have hrow := D.actionFinite_component_norm_le_row (ν := ν)
    (fun j => l1Chebyshev.OneSided.restr (h j)) l
  refine hrow.trans ((mul_le_mul_of_nonneg_right
    (Finset.le_sup' _ (Finset.mem_univ l)) (norm_nonneg _)).trans ?_)
  exact mul_le_mul_of_nonneg_left hr (finiteBlockMatrixNorm_nonneg (ν := ν) _)

/-- The identity minus the specified finite-block defect on the Chebyshev carrier. -/
def composedApproxCheb (D : SystemBlockDiagData L N) : XCheb ν L →L[ℝ] XCheb ν L :=
  LinearMap.mkContinuous
    { toFun h := h - defectCheb_apply D h
      map_add' h₁ h₂ := by rw [defectCheb_apply_add]; abel
      map_smul' r h := by rw [defectCheb_apply_smul]; simp [smul_sub] }
    (1 + finiteBlockMatrixNorm ν D.finBlock) fun h => by
      refine (norm_sub_le h _).trans ?_
      rw [add_mul, one_mul]
      exact add_le_add le_rfl (defectCheb_norm_le D h)

@[simp] lemma composedApproxCheb_apply (D : SystemBlockDiagData L N) (h : XCheb ν L) :
    composedApproxCheb D h = h - defectCheb_apply D h := rfl


/-! ### Key properties -/

/-- Z₀ bound: `‖id - composedApproxCheb D‖ ≤ Z₀`. -/
lemma composedApproxCheb_Z₀ (D : SystemBlockDiagData L N) {Z₀ : ℝ}
    (hZ₀ : finiteBlockMatrixNorm ν D.finBlock ≤ Z₀) :
    ‖ContinuousLinearMap.id ℝ (XCheb ν L) - composedApproxCheb (ν := ν) D‖ ≤ Z₀ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    ((finiteBlockMatrixNorm_nonneg (ν := ν) _).trans hZ₀) fun x => ?_
  rw [sub_apply, ContinuousLinearMap.id_apply, composedApproxCheb_apply,
    sub_sub_cancel]
  exact (defectCheb_norm_le D x).trans
    (mul_le_mul_of_nonneg_right hZ₀ (norm_nonneg x))

/-- The composed approximate derivative on the nonnegative modes. -/
theorem composedApproxCheb_toSeq_natCast (D : SystemBlockDiagData L N) (h : XCheb ν L)
    (l : Fin L) (n : ℕ) :
    l1Chebyshev.toSeq (composedApproxCheb (ν := ν) D h l) (n : ℤ) =
      l1Chebyshev.toSeq (h l) n - D.actionFinite (toCoeffCheb h) l n := by
  rw [composedApproxCheb_apply, Pi.sub_apply, l1Chebyshev.toSeq_sub,
    defectCheb_apply_toSeq_natCast]

/-- The composed approximate derivative is the identity on the negative modes. -/
theorem composedApproxCheb_toSeq_negSucc (D : SystemBlockDiagData L N) (h : XCheb ν L)
    (l : Fin L) (m : ℕ) :
    l1Chebyshev.toSeq (composedApproxCheb (ν := ν) D h l) (Int.negSucc m) =
      l1Chebyshev.toSeq (h l) (Int.negSucc m) := by
  rw [composedApproxCheb_apply, Pi.sub_apply, l1Chebyshev.toSeq_sub,
    defectCheb_apply_toSeq_negSucc, sub_zero]


end ChebyshevIVP

end
