import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PeriodicMultiplier
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PeriodicHead

/-! The periodic derivative on the bilateral Hilbert coefficient space.
The finite center acts by shifts. Each shifted term absorbs the ratio of
the output and input Laplacian weights into a bounded diagonal. -/
noncomputable section
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary
open scoped BigOperators ENNReal
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

private theorem translate_mem (r : ℤ) (x : SeriesL2) : Memℓp (fun i => x (i-r)) 2 := by
  have ht : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  exact (memℓp_gen_iff ht).2 (((lp.memℓp x).summable ht).comp_injective (Equiv.subRight r).injective)

def translateVec (r : ℤ) (x : SeriesL2) : SeriesL2 := ⟨fun i => x (i-r),translate_mem r x⟩

theorem translate_norm (r : ℤ) (x : SeriesL2) : ‖translateVec r x‖=‖x‖ := by
  have ht : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow ht,lp.norm_eq_tsum_rpow ht]
  congr 1
  exact (Equiv.subRight r).tsum_eq (fun i => ‖x i‖ ^ (2 : ℝ≥0∞).toReal)

def translate (r : ℤ) : SeriesL2 →L[ℂ] SeriesL2 :=
  ({ toFun := translateVec r
     map_add' := fun x y => by ext i; rfl
     map_smul' := fun a x => by ext i; rfl } : SeriesL2 →ₗ[ℂ] SeriesL2).mkContinuous 1
       (fun x => by rw [one_mul];exact (translate_norm r x).le)

def multSeries (s : Finset ℤ) (c : ℤ → ℂ) : SeriesL2 →L[ℂ] SeriesL2 :=
  ∑ r∈s, c r • translate r

private theorem sum_coeff (s : Finset ℤ) (f : ℤ → SeriesL2) (i : ℤ) :
    (∑ r∈s, f r) i = ∑ r∈s, f r i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert r s hr ih =>
    rw [Finset.sum_insert hr, Finset.sum_insert hr]
    change f r i + (∑ j∈s, f j) i=_
    rw [ih]

theorem multSeries_coeff (s : Finset ℤ) (c : ℤ → ℂ) (x : SeriesL2) (i : ℤ) :
    multSeries s c x i=∑ r∈s, c r*x (i-r) := by
  simp only [multSeries,sum_apply,sum_coeff]
  exact Finset.sum_congr rfl (fun _ _ => rfl)

theorem multSeries_norm (s : Finset ℤ) (c : ℤ → ℂ) : ‖multSeries s c‖≤ ∑ r∈s, ‖c r‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum;intro r _
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖c r • translateVec r x‖ ≤ _
  rw [norm_smul,translate_norm]

def lambdaAt (a : ℝ) (j : ℤ) : ℝ := 1+a*(j:ℝ)^2
def ratioAt (a : ℝ) (ell : ℤ → ℝ) (r j : ℤ) : ℝ := lambdaAt a (j+r)/(ell j*lambdaAt a j)

theorem ratio_bound (a : ℝ) (ha : 0≤a) (ell : ℤ → ℝ) {L : ℝ}
    (hg : ∀ j, |1/ell j|≤L) (r j : ℤ) : |ratioAt a ell r j| ≤ (2+2*a*(r:ℝ)^2)*L := by
  have hp (k : ℤ) : 0<lambdaAt a k := by unfold lambdaAt; positivity
  have hl : lambdaAt a (j+r) ≤ (2+2*a*(r:ℝ)^2)*lambdaAt a j := by
    have hsq : ((j:ℝ)+(r:ℝ))^2≤2*(j:ℝ)^2+2*(r:ℝ)^2 := by nlinarith [sq_nonneg ((j:ℝ)-(r:ℝ))]
    unfold lambdaAt
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hsq ha, mul_nonneg (sq_nonneg (a*(r:ℝ))) (sq_nonneg (j:ℝ))]
  rw [ratioAt,show lambdaAt a (j+r)/(ell j*lambdaAt a j)=
    (lambdaAt a (j+r)/lambdaAt a j)*(1/ell j) by ring,abs_mul,abs_of_pos (div_pos (hp _) (hp _))]
  exact mul_le_mul ((div_le_iff₀ (hp j)).2 hl) (hg j) (abs_nonneg _) (by positivity)

def ratioDiag (a : ℝ) (ha : 0≤a) (ell : ℤ → ℝ) (L : ℝ) (hL : 0≤L)
    (hg : ∀ j, |1/ell j|≤L) (r : ℤ) : SeriesL2 →L[ℂ] SeriesL2 :=
  diagonalOperator (fun j => (ratioAt a ell r j:ℂ)) _ (by positivity : 0≤(2+2*a*(r:ℝ)^2)*L)
    (fun j => by simpa using ratio_bound a ha ell hg r j)

def seriesDerivative (s : Finset ℤ) (u : ℤ → ℂ) (a : ℝ) (ha : 0≤a)
    (ell : ℤ → ℝ) (L : ℝ) (hL : 0≤L) (hg : ∀ j, |1/ell j|≤L) : SeriesL2 →L[ℂ] SeriesL2 :=
  ContinuousLinearMap.id ℂ _ + ∑ r∈s, (2*u r) • (translate r).comp (ratioDiag a ha ell L hL hg r)

theorem seriesDerivative_coeff (s : Finset ℤ) (u : ℤ → ℂ) (a : ℝ) (ha : 0≤a)
    (ell : ℤ → ℝ) (L : ℝ) (hL : 0≤L) (hg : ∀ j, |1/ell j|≤L) (x : SeriesL2) (i : ℤ) :
    seriesDerivative s u a ha ell L hL hg x i=x i +
      ∑ r∈s, 2*u r * (ratioAt a ell r (i-r):ℂ) * x (i-r) := by
  simp only [seriesDerivative,add_apply,ContinuousLinearMap.id_apply,sum_apply]
  change x i + (∑ r∈s, ((2*u r) • (translate r).comp (ratioDiag a ha ell L hL hg r)) x) i = _
  rw [sum_coeff]
  congr 1
  apply Finset.sum_congr rfl;intro r _
  change (2*u r)*((ratioAt a ell r (i-r):ℂ)*x (i-r)) = _
  ring

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
