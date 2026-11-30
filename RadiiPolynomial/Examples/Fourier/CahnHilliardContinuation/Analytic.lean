import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.ComplexEvaluation
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ProductCarrier
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.Diagonal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Normed.Module.Connected

/-!
Breden–Hénot, arXiv:2609.22689, §4.1, equations (48), (54)–(61).
Check the physical coverage of the pinched Coons chart from the Julia source, then
show how the actual cubic Cahn–Hilliard residual descends along an algebra slice.
-/

noncomputable section

open Set
open RadiiPolynomial RadiiPolynomial.lpOneAlg
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation

abbrev Point := ℝ × ℝ
def unitInterval : Set ℝ := Icc (-1) 1
def square : Set Point := unitInterval ×ˢ unitInterval
def lower (c : ℝ) : ℝ := 79/2 + 150*c^2
def region : Set Point :=
  {p | |p.1| ≤ 1/10 ∧ lower p.1 ≤ p.2 ∧ p.2 ≤ 41}

def alpha (t : ℝ) : ℝ := (t + 1) / 2

/-- Scalar-coordinate translation of `θ_edge` in the author's Julia code. -/
def edge (s t : ℝ) (f g : ℝ → ℝ) : ℝ :=
  f s + alpha t * (g (-s) - f s)

/-- Scalar-coordinate translation of `θ_corners`. -/
def corners (s t a b c d : ℝ) : ℝ :=
  a + alpha s * (b - a) + alpha t * (d - a + alpha s * (c - d - b + a))

def coonsCoord (f₁ f₂ f₃ f₄ : ℝ → ℝ) (p : Point) : ℝ :=
  edge p.1 p.2 f₁ f₃ + edge (-p.2) p.1 f₄ f₂ -
    corners p.1 p.2 (f₁ (-1)) (f₁ 1) (f₃ (-1)) (f₃ 1)

def pinchedSource (p : Point) : Point :=
  (coonsCoord (fun _ => -1/10) (fun t => t/10) (fun _ => 1/10) (fun t => -t/10) p,
   coonsCoord (fun _ => 41) (fun t => lower (t/10)) (fun _ => 41) (fun _ => 41) p)

def pinched (p : Point) : Point :=
  (p.2/10, 41 - (3/4)*(1+p.1)*(1-p.2^2))

theorem pinched_source_eq (p : Point) : pinchedSource p = pinched p := by
  apply Prod.ext <;> simp only [pinchedSource, pinched, coonsCoord, edge, alpha, corners, lower] <;> ring

theorem pinched_image : pinched '' square = region := by
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases hs with ⟨⟨hs₀, hs₁⟩, ⟨ht₀, ht₁⟩⟩
    have hp : 0 ≤ 1 + s.2 := by linarith
    have hsq : 0 ≤ 1 - s.2^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht₁) hp]
    show |s.2/10| ≤ 1/10 ∧ lower (s.2/10) ≤ 41-(3/4)*(1+s.1)*(1-s.2^2) ∧
      41-(3/4)*(1+s.1)*(1-s.2^2) ≤ 41
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · unfold lower
      nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) hsq]
    · nlinarith [mul_nonneg (show 0 ≤ 1+s.1 by linarith) hsq]
  · intro hp
    rcases hp with ⟨hc, hlo, hhi⟩
    have hcl := (abs_le.mp hc).1
    have hcu := (abs_le.mp hc).2
    let t : ℝ := 10*p.1
    have ht₀ : -1 ≤ t := by dsimp [t]; linarith
    have ht₁ : t ≤ 1 := by dsimp [t]; linarith
    have htpos : 0 ≤ 1+t := by linarith
    have hq : 0 ≤ 1-t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht₁) htpos]
    have hgap : 41 - p.2 ≤ (3/2)*(1-t^2) := by
      unfold lower at hlo
      dsimp [t]
      nlinarith
    by_cases hz : 1-t^2 = 0
    · refine ⟨(-1,t), ⟨⟨le_rfl, by norm_num⟩, ⟨ht₀, ht₁⟩⟩, ?_⟩
      apply Prod.ext
      · change t/10 = p.1
        dsimp [t]
        ring
      · change 41-(3/4)*(1+ -1)*(1-t^2) = p.2
        rw [hz]
        linarith
    · let d := (3/4)*(1-t^2)
      have hd : 0 < d := mul_pos (by norm_num) (lt_of_le_of_ne hq (Ne.symm hz))
      let s := (41-p.2)/d - 1
      have hlo' : -1 ≤ s := by
        dsimp [s]
        linarith [div_nonneg (sub_nonneg.mpr hhi) hd.le]
      have hhi' : s ≤ 1 := by
        have h : (41-p.2)/d ≤ 2 := (div_le_iff₀ hd).mpr (by dsimp [d]; linarith)
        dsimp [s]
        linarith
      refine ⟨(s,t), ⟨⟨hlo',hhi'⟩, ⟨ht₀,ht₁⟩⟩, ?_⟩
      apply Prod.ext
      · change t/10 = p.1
        dsimp [t]
        ring
      · change 41-(3/4)*(1+s)*(1-t^2) = p.2
        calc
          _ = 41 - (1+s)*d := by dsimp [d]; ring
          _ = _ := by dsimp [s]; field_simp [hd.ne']; ring

theorem pinched_source_image : pinchedSource '' square = region := by
  rw [show pinchedSource = pinched from funext pinched_source_eq, pinched_image]

/-- The complete fiber relation, including the two collapsed edges. -/
theorem pinched_fiber (p q : Point) :
    pinched p = pinched q ↔ p.2 = q.2 ∧ (p.1 = q.1 ∨ p.2 = -1 ∨ p.2 = 1) := by
  constructor
  · intro h
    have ht : p.2 = q.2 := by
      have h₁ := congrArg Prod.fst h
      change p.2/10 = q.2/10 at h₁
      linarith
    refine ⟨ht, ?_⟩
    have hb := congrArg Prod.snd h
    change 41-(3/4)*(1+p.1)*(1-p.2^2) = 41-(3/4)*(1+q.1)*(1-q.2^2) at hb
    rw [← ht] at hb
    have h0 : (p.1-q.1)*((1-p.2)*(1+p.2)) = 0 := by nlinarith
    rcases mul_eq_zero.mp h0 with hs | ht'
    · exact Or.inl (sub_eq_zero.mp hs)
    · rcases mul_eq_zero.mp ht' with h | h
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inl (by linarith))
  · rintro ⟨ht, hs | hn | hp⟩
    · exact congrArg pinched (Prod.ext hs ht)
    · apply Prod.ext
      · change p.2/10 = q.2/10
        rw [ht]
      · have hq := ht.symm.trans hn
        norm_num [pinched, hn, hq]
    · apply Prod.ext
      · change p.2/10 = q.2/10
        rw [ht]
      · have hq := ht.symm.trans hp
        norm_num [pinched, hp, hq]

theorem pinched_unique_away_from_tips {p : Point} (hp : p ∈ region) (hc : |p.1| < 1/10) :
    ∃! s, s ∈ square ∧ pinchedSource s = p := by
  have h : p ∈ pinched '' square := by rwa [pinched_image]
  obtain ⟨s, hs, he⟩ := h
  refine ⟨s, ⟨hs, (pinched_source_eq s).trans he⟩, ?_⟩
  rintro t ⟨_, ht⟩
  rw [pinched_source_eq] at ht
  have hh := (pinched_fiber t s).mp (ht.trans he.symm)
  obtain ⟨hy, hx | hn | hp⟩ := hh
  · exact Prod.ext hx hy
  · have hd := congrArg Prod.fst ht
    change t.2/10 = p.1 at hd
    rw [hn] at hd
    have habs := (abs_lt.mp hc).1
    linarith
  · have hd := congrArg Prod.fst ht
    change t.2/10 = p.1 at hd
    rw [hp] at hd
    have habs := (abs_lt.mp hc).2
    linarith

theorem pinched_tip_fibers {t : ℝ} (ht : t = -1 ∨ t = 1) :
    {p ∈ square | pinchedSource p = (t/10, 41)} = unitInterval ×ˢ ({t} : Set ℝ) := by
  have ht' : t ∈ unitInterval := by rcases ht with rfl | rfl <;> norm_num [unitInterval]
  have htip : pinched (-1,t) = (t/10, 41) := by
    apply Prod.ext <;> norm_num [pinched]
  ext p
  change p ∈ square ∧ pinchedSource p = (t/10, 41) ↔ p.1 ∈ unitInterval ∧ p.2 = t
  rw [pinched_source_eq, ← htip, pinched_fiber]
  change (p.1 ∈ unitInterval ∧ p.2 ∈ unitInterval) ∧
    (p.2 = t ∧ (p.1 = -1 ∨ p.2 = -1 ∨ p.2 = 1)) ↔ p.1 ∈ unitInterval ∧ p.2 = t
  constructor
  · exact fun h => ⟨h.1.1, h.2.1⟩
  · rintro ⟨h₁, rfl⟩
    exact ⟨⟨h₁, ht'⟩, rfl, Or.inr ht⟩

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation

namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation

open scoped BigOperators

abbrev Grid := ℤ × ℤ × ℤ
abbrev Spatial := lpOneAlg ℤ (WeightedScalar ℂ unitWeight)
abbrev Family := lpOneAlg Grid (WeightedScalar ℂ unitWeight)

abbrev spatialAtom (k : ℤ) : Spatial := single k 1
abbrev familyAtom (n : Grid) : Family := single n 1

def phase (s : Point) (n : Grid) : ℂ :=
  circleChar (Real.arccos s.1) n.2.1 * circleChar (Real.arccos s.2) n.2.2

private theorem phase_add (s : Point) (m n : Grid) :
    phase s (m+n) = phase s m * phase s n := by
  simp only [phase, Prod.fst_add, Prod.snd_add, circleChar_add]
  ring

private def sliceColumn (s : Point) (n : Grid) : Spatial := phase s n • spatialAtom n.1

private theorem sliceCol_bound (s : Point) (n : Grid) :
    ‖sliceColumn s n‖ ≤ 1 * FiberTrivialization.weight (E := WeightedScalar ℂ unitWeight) n := by
  rw [sliceColumn, norm_smul, norm_single, WeightedScalar.fiberTrivialization_weight,
    WeightedScalar.fiberTrivialization_weight]
  simp [phase, norm_circleChar, unitWeight]

private theorem sliceCol_zero (s : Point) : sliceColumn s 0 = 1 := by
  simp [sliceColumn, phase, circleChar_zero, one_eq_single_zero]

private theorem sliceCol_add (s : Point) (m n : Grid) :
    sliceColumn s (m+n) = sliceColumn s m * sliceColumn s n := by
  simp only [sliceColumn, phase_add, Prod.fst_add, smul_mul_smul_comm,
    single_mul_single, mul_one]

/-- Partial evaluation in both parameter coordinates, retaining all spatial modes.
It is multiplicative on Laurent storage, and on the even parameter sector it evaluates the
two Chebyshev series through `s_j = cos(arccos(s_j))`. -/
def slice (s : Point) : Family →A[ℂ] Spatial :=
  liftAlgHom (sliceColumn s) 1 (sliceCol_bound s) (sliceCol_zero s) (sliceCol_add s)

theorem slice_atom (s : Point) (n : Grid) :
    slice s (familyAtom n) = phase s n • spatialAtom n.1 :=
  liftAlgHom_single _ _ _ _ _ n

theorem slice_contracts (s : Point) (u : Family) : ‖slice s u‖ ≤ ‖u‖ := by
  unfold slice
  simpa only [one_mul] using
    norm_liftAlgHom_apply_le (sliceColumn s) 1 (sliceCol_bound s) (sliceCol_zero s) (sliceCol_add s) u

def gen₁ : Family := (1/2 : ℂ) • (familyAtom (0,1,0) + familyAtom (0,-1,0))
def gen₂ : Family := (1/2 : ℂ) • (familyAtom (0,0,1) + familyAtom (0,0,-1))

private theorem cheb_first (t : ℝ) :
    circleChar (Real.arccos t) 1 + circleChar (Real.arccos t) (-1) =
      2 * ((Real.cos (Real.arccos t) : ℝ) : ℂ) := by
  rw [circleChar_add_neg]
  simp [chebTComplex, Polynomial.Chebyshev.T_one]

private theorem slice_gen₁ {s : Point} (hs : s ∈ square) :
    slice s gen₁ = (s.1 : ℂ) • (1 : Spatial) := by
  rw [gen₁, map_smul, map_add, slice_atom, slice_atom]
  change (1/2 : ℂ) •
    (phase s (0,1,0) • spatialAtom 0 + phase s (0,-1,0) • spatialAtom 0) = _
  rw [← add_smul, smul_smul, show spatialAtom 0 = (1 : Spatial) from one_eq_single_zero.symm]
  simp only [phase, circleChar_zero, mul_one]
  rw [cheb_first, Real.cos_arccos hs.1.1 hs.1.2]
  congr 1
  ring

private theorem slice_gen₂ {s : Point} (hs : s ∈ square) :
    slice s gen₂ = (s.2 : ℂ) • (1 : Spatial) := by
  rw [gen₂, map_smul, map_add, slice_atom, slice_atom]
  change (1/2 : ℂ) •
    (phase s (0,0,1) • spatialAtom 0 + phase s (0,0,-1) • spatialAtom 0) = _
  rw [← add_smul, smul_smul, show spatialAtom 0 = (1 : Spatial) from one_eq_single_zero.symm]
  simp only [phase, circleChar_zero, one_mul]
  rw [cheb_first, Real.cos_arccos hs.2.1 hs.2.2]
  congr 1
  ring

def chartC : Family := (1/10 : ℂ) • gen₂
def chartBeta : Family := 41 - (3/4 : ℂ) • ((1+gen₁)*(1-gen₂^2))

theorem slice_parameters {s : Point} (hs : s ∈ square) :
    slice s chartC = ((pinchedSource s).1 : ℂ) • (1 : Spatial) ∧
    slice s chartBeta = ((pinchedSource s).2 : ℂ) • (1 : Spatial) := by
  rw [pinched_source_eq]
  constructor
  · rw [chartC, map_smul, slice_gen₂ hs, smul_smul]
    simp only [pinched, Complex.ofReal_div, Complex.ofReal_ofNat]
    congr 1
    ring
  · simp only [chartBeta, map_sub, map_ofNat, map_mul, map_add, map_one, map_pow,
      slice_gen₁ hs, slice_gen₂ hs, pinched, Algebra.smul_def, mul_one]
    rw [show slice s ((algebraMap ℂ Family) (3/4)) = (algebraMap ℂ Spatial) (3/4)
      from (slice s).toAlgHom.commutes _]
    have h : (41 : ℂ) - 3/4 * ((1+(s.1:ℂ)) * (1-(s.2:ℂ)^2)) =
        ((41 - (3/4)*(1+s.1)*(1-s.2^2) : ℝ) : ℂ) := by
      push_cast
      ring
    simpa only [map_ofNat, map_sub, map_mul, map_add, map_one, map_pow]
      using congrArg (algebraMap ℂ Spatial) h

/-- Fourier multiplier for the spatial Laplacian on the mode with index `k`. -/
def lap (k : ℤ) : ℂ := ((-(Real.pi * (k : ℝ))^2 : ℝ) : ℂ)

def lapRescale (k : ℤ) : ℂ := if k = 0 then 1 else (lap k)⁻¹
def dropConstant (k : ℤ) : ℂ := if k = 0 then 0 else 1

@[simp] theorem lap_zero : lap 0 = 0 := by simp [lap]

private theorem lap_nonzero (k : ℤ) (hk : k ≠ 0) : lap k ≠ 0 := by
  simp [lap, Real.pi_ne_zero, hk]

private theorem lapRescale_bound (k : ℤ) : ‖lapRescale k‖ ≤ 1 := by
  unfold lapRescale
  split_ifs with hk
  · simp
  · have hki : (1 : ℤ) ≤ |k| := by
      rcases lt_or_gt_of_ne hk with hn | hp
      · rw [abs_of_neg hn]
        omega
      · rw [abs_of_pos hp]
        omega
    have hk' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hki
    have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
    have hprod : 1 ≤ Real.pi * |(k : ℝ)| := by
      simpa using mul_le_mul hπ hk' zero_le_one (le_of_lt Real.pi_pos)
    rw [norm_inv, lap, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_pow, abs_mul,
      abs_of_pos Real.pi_pos, inv_le_one_iff₀]
    exact Or.inr (one_le_pow₀ hprod)

private theorem dropConstant_bound (k : ℤ) : ‖dropConstant k‖ ≤ 1 := by
  unfold dropConstant
  split_ifs <;> simp

def spatialLapRescale : Spatial →L[ℂ] Spatial :=
  diagCLM lapRescale 1 lapRescale_bound
def familyLapRescale : Family →L[ℂ] Family :=
  diagCLM (lapRescale ∘ Prod.fst) 1 fun n => lapRescale_bound n.1

def spatialDropConstant : Spatial →L[ℂ] Spatial :=
  diagCLM dropConstant 1 dropConstant_bound
def familyDropConstant : Family →L[ℂ] Family :=
  diagCLM (dropConstant ∘ Prod.fst) 1 fun n => dropConstant_bound n.1

private theorem slice_diag (s : Point) (a : ℤ → ℂ) (h : ∀ k, ‖a k‖ ≤ 1) :
    (slice s).toContinuousLinearMap.comp (diagCLM (a ∘ Prod.fst) 1 (fun n : Grid => h n.1))
      = (diagCLM a 1 h).comp (slice s).toContinuousLinearMap := by
  apply continuousLinearMap_ext
  intro n
  simp only [ContinuousLinearMap.comp_apply, ContinuousAlgHom.coe_toContinuousLinearMap]
  rw [diagCLM_single, mul_one, single_smul, map_smul, slice_atom, map_smul,
    diagCLM_single, mul_one, single_smul, smul_smul, smul_smul]
  rw [Function.comp_apply, mul_comm]

/-- The spatial constant embedding is the scalar multiple of the zeroth Fourier atom. -/
def spatialConstant (c : ℝ) : Spatial := (c : ℂ) • 1
def nonlinear (p : Point) (v : Spatial) : Spatial :=
  spatialConstant p.2 * (v - v^3 - spatialConstant p.1)

/-- The preconditioned §4.1 operator. Zero mode is the original algebraic mass row.
Each nonzero spatial row has been multiplied by the inverse Laplacian there. -/
def chartResidual (u : Family) : Family :=
  familyDropConstant u + familyLapRescale (chartBeta * (u - u^3 - chartC))

def spatialResidual (p : Point) (v : Spatial) : Spatial :=
  spatialDropConstant v + spatialLapRescale (nonlinear p v)

theorem slice_residual {s : Point} (hs : s ∈ square) (u : Family) :
    slice s (chartResidual u) = spatialResidual (pinchedSource s) (slice s u) := by
  obtain ⟨hc, hβ⟩ := slice_parameters hs
  have hdrop := DFunLike.congr_fun (slice_diag s dropConstant dropConstant_bound) u
  have hscale := DFunLike.congr_fun (slice_diag s lapRescale lapRescale_bound)
    (chartBeta * (u - u^3 - chartC))
  change slice s (familyDropConstant u) = spatialDropConstant (slice s u) at hdrop
  change slice s (familyLapRescale _) = spatialLapRescale (slice s _) at hscale
  simp only [chartResidual, spatialResidual, nonlinear, spatialConstant, map_add, hdrop, hscale,
    map_mul, map_sub, map_pow, hc, hβ]

/-- The original cosine-mode residual (56)–(57), in symmetric bilateral storage. -/
def SteadyMode (p : Point) (v : Spatial) : Prop :=
  ∀ k, lap k * toRealSeq v k + toRealSeq (nonlinear p v) k = 0

private theorem residual_rows_iff {ι : Type*} [AddCommMonoid ι] (mode : ι → ℤ)
    (v n : lpOneAlg ι (WeightedScalar ℂ unitWeight)) :
    diagCLM (dropConstant ∘ mode) 1 (fun i => dropConstant_bound (mode i)) v +
        diagCLM (lapRescale ∘ mode) 1 (fun i => lapRescale_bound (mode i)) n = 0 ↔
      ∀ i, lap (mode i) * toRealSeq v i + toRealSeq n i = 0 := by
  let D := diagCLM (dropConstant ∘ mode) 1 (fun i => dropConstant_bound (mode i)) v +
    diagCLM (lapRescale ∘ mode) 1 (fun i => lapRescale_bound (mode i)) n
  let I := fun i : ι => dropConstant (mode i) * toRealSeq v i +
    lapRescale (mode i) * toRealSeq n i
  have hI (i : ι) : toRealSeq D i = I i := by
    dsimp only [D]
    rw [toRealSeq_add]
    simp only [Pi.add_apply, toRealSeq_diagCLM, Function.comp_apply, I]
  have hi (i : ι) : I i = 0 ↔ lap (mode i) * toRealSeq v i + toRealSeq n i = 0 := by
    by_cases hk : mode i = 0
    · simp [I, dropConstant, lapRescale, hk]
    · have h : lap (mode i) ≠ 0 := lap_nonzero _ hk
      have he : lap (mode i) * I i = lap (mode i) * toRealSeq v i + toRealSeq n i := by
        simp only [I, dropConstant, lapRescale, ite_eq_right hk, one_mul, mul_add,
          ← mul_assoc, mul_inv_cancel₀ h]
      rw [← he, mul_eq_zero, or_iff_right h]
  change D = 0 ↔ _
  constructor
  · intro h i
    apply (hi i).mp
    rw [← hI, h, toRealSeq_zero, Pi.zero_apply]
  · intro h
    apply lpOneAlg.ext_toRealSeq
    funext i
    rw [toRealSeq_zero, Pi.zero_apply, hI]
    exact (hi i).mpr (h i)

theorem spatial_residual_iff (p : Point) (v : Spatial) :
    spatialResidual p v = 0 ↔ SteadyMode p v :=
  residual_rows_iff id v (nonlinear p v)

/-- The original tensor Chebyshev–cosine residual rows of §4.1. -/
def FamilySteadyMode (u : Family) : Prop :=
  ∀ i, lap i.1 * toRealSeq u i + toRealSeq (chartBeta * (u-u^3-chartC)) i = 0

theorem chart_residual_iff (u : Family) : chartResidual u = 0 ↔ FamilySteadyMode u :=
  residual_rows_iff Prod.fst u (chartBeta * (u-u^3-chartC))

/-- The unbounded spatial Laplacian of the slice is summable by the steady residual identity. -/
theorem lap_on_solution {p : Point} {v : Spatial} (h : SteadyMode p v) :
    Summable (fun k => ‖lap k * toRealSeq v k‖) := by
  have hs : Summable (fun k => ‖toRealSeq (nonlinear p v) k‖) := by
    apply (summable_norm (nonlinear p v)).congr
    intro k
    rw [lpOneAlg.norm_eq_abs_toReal_mul_weight, WeightedScalar.fiberTrivialization_weight,
      unitWeight, mul_one]
  refine hs.congr fun k => ?_
  rw [eq_neg_of_add_eq_zero_left (h k), norm_neg]

/-- Direct coefficient-mode validation over the authors' physical parameter set. -/
theorem pinched_equilibrium_coverage (u approximation : Family) (r : ℝ)
    (hz : chartResidual u = 0) (hr : ‖u-approximation‖ ≤ r) :
    ∀ p ∈ region, ∃ s ∈ square, pinchedSource s = p ∧
      SteadyMode p (slice s u) ∧ Summable (fun k => ‖lap k * toRealSeq (slice s u) k‖) ∧
      ‖slice s u - slice s approximation‖ ≤ r := by
  intro p hp
  have h : p ∈ pinchedSource '' square := by rwa [pinched_source_image]
  obtain ⟨s, hs, rfl⟩ := h
  have hk := slice_residual hs u
  rw [hz, map_zero] at hk
  have hv := (spatial_residual_iff _ _).mp hk.symm
  refine ⟨s, hs, rfl, hv, lap_on_solution hv, ?_⟩
  rw [← map_sub]
  exact (slice_contracts s _).trans hr

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation

namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation

private def flipX : Grid ≃ Grid where
  toFun n := (-n.1,n.2)
  invFun n := (-n.1,n.2)
  left_inv n := by simp
  right_inv n := by simp

private def flipS₁ : Grid ≃ Grid where
  toFun n := (n.1,-n.2.1,n.2.2)
  invFun n := (n.1,-n.2.1,n.2.2)
  left_inv n := by simp
  right_inv n := by simp

private def flipS₂ : Grid ≃ Grid where
  toFun n := (n.1,n.2.1,-n.2.2)
  invFun n := (n.1,n.2.1,-n.2.2)
  left_inv n := by simp
  right_inv n := by simp

structure CosineFamily (u : Family) : Prop where
  spatial : ∀ n : Grid, toRealSeq u (-n.1,n.2) = toRealSeq u n
  param₁ : ∀ n : Grid, toRealSeq u (n.1,-n.2.1,n.2.2) = toRealSeq u n
  param₂ : ∀ n : Grid, toRealSeq u (n.1,n.2.1,-n.2.2) = toRealSeq u n
  real : ∀ n : Grid, (toRealSeq u n).im = 0

def CosineSpatial (v : Spatial) : Prop :=
  (∀ k : ℤ, toRealSeq v (-k) = toRealSeq v k) ∧
  (∀ k : ℤ, (toRealSeq v k).im = 0)

private theorem sum_reflection_average {F : Grid → Spatial} (hF : Summable F) (e : Grid ≃ Grid) :
    (∑' n, F n) = ∑' n, (1/2 : ℂ) • (F n + F (e n)) := by
  have he := hF.comp_injective e.injective
  have havg := (hF.add he).tsum_const_smul (1/2 : ℂ)
  change tsum (fun n : Grid => (1/2 : ℂ) • (F n + F (e n))) =
    (1/2 : ℂ) • tsum (fun n : Grid => F n + F (e n)) at havg
  have hadd := hF.tsum_add he
  change tsum (fun n : Grid => F n + F (e n)) = (∑' n, F n) + (∑' n, F (e n)) at hadd
  rw [havg, hadd, e.tsum_eq F, ← two_smul ℂ, smul_smul]
  norm_num

private theorem phase_average (t : ℝ) (ht : t ∈ unitInterval) (n : ℤ) :
    (1/2 : ℂ) * (circleChar (Real.arccos t) n + circleChar (Real.arccos t) (-n)) =
      chebTComplex n t := by
  rw [circleChar_add_neg, Real.cos_arccos ht.1 ht.2]
  ring

private theorem summable_columns (q : Grid → ℂ) (hq : ∀ n, ‖q n‖ ≤ 1) (u : Family) :
    Summable (fun n => ((toRealSeq u n) * q n) • spatialAtom n.1) := by
  have h : ∀ n, ‖q n • spatialAtom n.1‖ ≤
      1 * FiberTrivialization.weight (E := WeightedScalar ℂ unitWeight) n := by
    intro n
    rw [norm_smul, norm_single, WeightedScalar.fiberTrivialization_weight,
      WeightedScalar.fiberTrivialization_weight]
    simpa [unitWeight] using hq n
  refine (liftCLM_summable (fun n => q n • spatialAtom n.1) h u).congr ?_
  intro n
  rw [smul_smul]

theorem slice_is_chebyshev {s : Point} (hs : s ∈ square) {u : Family}
    (h₁ : ∀ n : Grid, toRealSeq u (n.1,-n.2.1,n.2.2) = toRealSeq u n)
    (h₂ : ∀ n : Grid, toRealSeq u (n.1,n.2.1,-n.2.2) = toRealSeq u n) :
    slice s u = ∑' n : Grid, (toRealSeq u n * (chebTComplex n.2.1 s.1 *
        chebTComplex n.2.2 s.2)) • spatialAtom n.1 := by
  let F₀ : Grid → Spatial := fun n => (toRealSeq u n * phase s n) • spatialAtom n.1
  let F₁ : Grid → Spatial := fun n => (toRealSeq u n * (chebTComplex n.2.1 s.1 *
    circleChar (Real.arccos s.2) n.2.2)) • spatialAtom n.1
  have h₀ : Summable F₀ := summable_columns (phase s)
    (fun n => by simp [phase, norm_circleChar]) u
  have hsF₁ : Summable F₁ := summable_columns _ (fun n => by
    rw [norm_mul, norm_circleChar, mul_one]
    exact norm_chebTComplex_le hs.1 n.2.1) u
  calc
    slice s u = ∑' n, F₀ n := by
      rw [slice, liftAlgHom_apply, liftCLM_apply]
      apply tsum_congr
      intro n
      rw [sliceColumn, smul_smul]
    _ = ∑' n, F₁ n := by
      rw [sum_reflection_average h₀ flipS₁]
      apply tsum_congr
      intro n
      simp only [F₀, F₁, flipS₁, Equiv.coe_fn_mk, h₁, phase, ← add_smul, smul_smul]
      congr 1
      rw [← phase_average _ hs.1]
      ring
    _ = _ := by
      rw [sum_reflection_average hsF₁ flipS₂]
      apply tsum_congr
      intro n
      simp only [F₁, flipS₂, Equiv.coe_fn_mk, h₂, ← add_smul, smul_smul]
      congr 1
      rw [← phase_average _ hs.2]
      ring

private def kernelCoeff (s : Point) (u : Family) (k : ℤ) (n : Grid) : ℂ :=
  toRealSeq u n * (chebTComplex n.2.1 s.1 * chebTComplex n.2.2 s.2) *
    (if k = n.1 then 1 else 0)

private theorem summable_kernel {s : Point} (hs : s ∈ square) (u : Family) (k : ℤ) :
    Summable (kernelCoeff s u k) := by
  have h := summable_columns (fun n => chebTComplex n.2.1 s.1 * chebTComplex n.2.2 s.2)
    (fun n => by
      rw [norm_mul]
      simpa using mul_le_mul (norm_chebTComplex_le hs.1 n.2.1)
        (norm_chebTComplex_le hs.2 n.2.2) (norm_nonneg _) zero_le_one) u
  refine ((coeffCLM (E := WeightedScalar ℂ unitWeight) k).summable h).congr ?_
  intro n
  rw [map_smul, coeffCLM_apply, toRealSeq_single, smul_eq_mul]
  rfl

private theorem slice_cheb_coeff {s : Point} (hs : s ∈ square)
    {u : Family} (hu : CosineFamily u) (k : ℤ) :
    toRealSeq (slice s u) k = ∑' n, kernelCoeff s u k n := by
  have h := summable_columns (fun n => chebTComplex n.2.1 s.1 * chebTComplex n.2.2 s.2)
    (fun n => by
      rw [norm_mul]
      simpa using mul_le_mul (norm_chebTComplex_le hs.1 n.2.1)
        (norm_chebTComplex_le hs.2 n.2.2) (norm_nonneg _) zero_le_one) u
  rw [← coeffCLM_apply, slice_is_chebyshev hs hu.param₁ hu.param₂,
    (coeffCLM (E := WeightedScalar ℂ unitWeight) k).map_tsum h]
  apply tsum_congr
  intro n
  rw [map_smul, coeffCLM_apply, toRealSeq_single, smul_eq_mul]
  rfl

theorem cosine_slice {s : Point} (hs : s ∈ square) {u : Family} (hu : CosineFamily u) :
    CosineSpatial (slice s u) := by
  constructor
  · intro k
    rw [slice_cheb_coeff hs hu, slice_cheb_coeff hs hu, ← flipX.tsum_eq (kernelCoeff s u (-k))]
    apply tsum_congr
    intro n
    simp only [kernelCoeff, flipX, Equiv.coe_fn_mk, hu.spatial, neg_inj]
  · intro k
    rw [slice_cheb_coeff hs hu]
    change Complex.imCLM (∑' n, kernelCoeff s u k n) = 0
    rw [Complex.imCLM.map_tsum (summable_kernel hs u k)]
    have he (n : Grid) : Complex.imCLM (kernelCoeff s u k n) = 0 := by
      by_cases h : k = n.1
      · have h₁ : (chebTComplex n.2.1 s.1).im = 0 := Complex.ofReal_im _
        have h₂ : (chebTComplex n.2.2 s.2).im = 0 := Complex.ofReal_im _
        rw [kernelCoeff, ite_eq_left h, mul_one]
        simp only [Complex.imCLM_apply, Complex.mul_im,
          hu.real, h₁, h₂, mul_zero, zero_mul, add_zero]
      · simp [kernelCoeff, h]
    simp_rw [he, tsum_zero]

/-- Partial evaluation carries a coefficient enclosure to every parameter in the pinched region, including both tips. -/
theorem pinched_cosine_equilibrium_coverage (u center : Family) {r : ℝ}
    (heven : CosineFamily u) (hz : chartResidual u = 0)
    (hr : ‖u-center‖ ≤ r) :
    ∀ p ∈ region, ∃ s ∈ square, pinchedSource s = p ∧ CosineSpatial (slice s u) ∧
      SteadyMode p (slice s u) ∧ Summable (fun k => ‖lap k * toRealSeq (slice s u) k‖) ∧
      ‖slice s u - slice s center‖ ≤ r := by
  intro p hp
  obtain ⟨s, hs, hchart, hx, hdom, herr⟩ :=
    pinched_equilibrium_coverage u center _ hz hr p hp
  exact ⟨s, hs, hchart, cosine_slice hs heven, hx, hdom, herr⟩

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation

namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation

/-- The Fourier zero-mode gives the mass coordinate of the even cosine profile. -/
def mass (v : Spatial) : ℝ := (toRealSeq v 0).re

theorem mass_eq_constant_add_cubic {p : Point} (hβ : p.2 ≠ 0)
    {v : Spatial} (hv : SteadyMode p v) : mass v = p.1 + mass (v^3) := by
  have h := hv 0
  have hc : toRealSeq (spatialConstant p.1) 0 = (p.1 : ℂ) := by
    unfold spatialConstant
    rw [toRealSeq_smul, Pi.smul_apply, smul_eq_mul, one_eq_single_zero, toRealSeq_single]
    simp
  rw [lap_zero, zero_mul, zero_add, nonlinear, spatialConstant, smul_mul_assoc, one_mul,
    toRealSeq_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero] at h
  replace h := h.resolve_left (Complex.ofReal_ne_zero.mpr hβ)
  rw [toRealSeq_sub, Pi.sub_apply, toRealSeq_sub, Pi.sub_apply, hc] at h
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
  unfold mass
  linarith

theorem mass_error {v w : Spatial} {r : ℝ} (h : ‖v-w‖ ≤ r) : |mass v - mass w| ≤ r := by
  have hmode : ‖toRealSeq (v-w) 0‖ ≤ ‖v-w‖ := by
    have he := norm_apply_le_norm (v-w) 0
    rw [lpOneAlg.norm_eq_abs_toReal_mul_weight, WeightedScalar.fiberTrivialization_weight,
      unitWeight, mul_one] at he
    exact he
  have hre := Complex.abs_re_le_norm (toRealSeq (v-w) 0)
  rw [toRealSeq_sub, Pi.sub_apply, Complex.sub_re] at hre
  exact hre.trans (hmode.trans h)

/-- The mean and mode bounds are on the actual parameter region, with full spatial state. -/
theorem pinched_mass_coverage (u center : Family) {r : ℝ}
    (hu : CosineFamily u) (hz : chartResidual u = 0) (hr : ‖u-center‖ ≤ r) :
    ∀ p ∈ region, ∃ s ∈ square, pinchedSource s = p ∧
      CosineSpatial (slice s u) ∧ SteadyMode p (slice s u) ∧
      mass (slice s u) = p.1 + mass ((slice s u)^3) ∧
      |mass (slice s u) - mass (slice s center)| ≤ r := by
  intro p hp
  obtain ⟨s, hs, he, hcos, hsteady, _, herr⟩ :=
    pinched_cosine_equilibrium_coverage u center hu hz hr p hp
  have hβ : p.2 ≠ 0 := by
    have hlo : lower p.1 ≤ p.2 := hp.2.1
    unfold lower at hlo
    nlinarith [sq_nonneg p.1]
  exact ⟨s, hs, he, hcos, hsteady, mass_eq_constant_add_cubic hβ hsteady, mass_error herr⟩

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation

namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation

def profile (v : Spatial) (y : ℝ) : ℝ :=
  Fourier.realRealization (toRealSeq v) (Real.pi * y)

theorem mass_eq_integral (v : Spatial) (hv : ∀ k : ℤ, toRealSeq v (-k) = toRealSeq v k) :
    (∫ y in (0 : ℝ)..1, profile v y) = mass v := by
  let f := Fourier.realRealization (toRealSeq v)
  have hc : Summable (fun k => ‖toRealSeq v k‖) := by
    apply (summable_norm v).congr
    intro k
    rw [lpOneAlg.norm_eq_abs_toReal_mul_weight, WeightedScalar.fiberTrivialization_weight,
      unitWeight, mul_one]
  have hcont : Continuous f := Fourier.continuous_realRealization hc
  have hperiod (t : ℝ) : f (2*Real.pi-t) = f t := by
    have hP := Fourier.realRealization_periodic (toRealSeq v) (-t)
    have hE : f (-t) = f t :=
      congrArg Complex.re (Fourier.realization_neg_of_even hv t)
    have he := hP.trans hE
    simpa only [sub_eq_add_neg, add_comm] using he
  have hreflect : (∫ t in Real.pi..(2*Real.pi), f t) = ∫ t in (0 : ℝ)..Real.pi, f t := by
    calc
      _ = ∫ t in (2*Real.pi-Real.pi)..(2*Real.pi-0), f t := by congr 1 <;> ring
      _ = ∫ t in (0 : ℝ)..Real.pi, f (2*Real.pi-t) :=
        (intervalIntegral.integral_comp_sub_left f (2*Real.pi)).symm
      _ = _ := intervalIntegral.integral_congr fun t _ => hperiod t
  have hm : (∫ t in (0 : ℝ)..(2*Real.pi), f t) = (2*Real.pi) * mass v :=
    Fourier.integral_realRealization hc
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (0:ℝ) Real.pi) (hcont.intervalIntegrable Real.pi (2*Real.pi)),
    hreflect] at hm
  change (∫ y in (0 : ℝ)..1, f (Real.pi*y)) = _
  rw [intervalIntegral.integral_comp_mul_left f Real.pi_ne_zero, mul_zero, mul_one, smul_eq_mul]
  rw [← div_eq_inv_mul, div_eq_iff Real.pi_ne_zero]
  linarith

/-- The error bound in the physical integral of the cosine profile, over the full region.
The family premise is the unpreconditioned steady equation in the source coefficients. -/
theorem pinched_integrated_mass_coverage (u center : Family) {r : ℝ}
    (hu : CosineFamily u) (ha : CosineFamily center) (hz : FamilySteadyMode u)
    (hr : ‖u-center‖ ≤ r) :
    ∀ p ∈ region, ∃ s ∈ square, pinchedSource s = p ∧ SteadyMode p (slice s u) ∧
      |(∫ y in (0:ℝ)..1, profile (slice s u) y) -
        (∫ y in (0:ℝ)..1, profile (slice s center) y)| ≤ r := by
  intro p hp
  obtain ⟨s, hs, he, hv, hx, _, herr⟩ :=
    pinched_mass_coverage u center hu ((chart_residual_iff u).mpr hz) hr p hp
  refine ⟨s, hs, he, hx, ?_⟩
  rwa [mass_eq_integral _ hv.1, mass_eq_integral _ (cosine_slice hs ha).1]

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
