import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PQFormula
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.HeadHilbert
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open scoped BigOperators

private theorem D_finite_row (w : WaveCase) (x y : SeriesL2)
    (hxy : ∀ i : ℤ, i.natAbs≤2*w.data.order → x i=y i) (k : ℤ) (hk : k.natAbs≤w.data.order) :
    D w x k = D w y k := by
  unfold D
  rw [cellDerivative_coeff,cellDerivative_coeff,hxy k (by omega)]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  have hs := Finset.mem_Icc.mp hr
  rw [hxy (k-r) (by omega)]

theorem pq_locality (w : WaveCase) (x : SeriesL2) :
    lowCut w.data.order (waveDefect w x) =
      lowCut w.data.order (waveDefect w (lowCut (2*w.data.order) x)) := by
  ext i
  by_cases hi : i.natAbs≤w.data.order
  · simp only [lowCut_coeff,ite_eq_left hi]
    change x i - B w (D w x) i = (lowCut (2*w.data.order) x) i-B w (D w (lowCut (2*w.data.order) x)) i
    rw [lowCut_coeff,ite_eq_left (by omega)]
    unfold B
    rw [seriesB_coeff,seriesB_coeff,dite_eq_left hi,dite_eq_left hi]
    congr 1;apply Finset.sum_congr rfl
    intro k _
    rw [D_finite_row w x (lowCut (2*w.data.order) x) (by intro j hj;rw [lowCut_coeff,ite_eq_left hj])
      (k.val:ℤ) (by rw [Int.natAbs_natCast];omega)]
  · simp [lowCut_coeff,hi]

def pqMassSq (w : WaveCase) : ℝ :=
  ∑ i : Fin (w.data.order+1), ∑ j : Fin w.data.order,
    (pqValue w i (w.data.order+1+j.val))^2

private theorem band_expand (N : ℕ) (x : SeriesL2) (he : SeriesEven x) :
    lowCut (2*N) (highCut N x) =
      ∑ s : Fin N, x ((N+1+s.val:ℕ):ℤ) • pairedMode (N+1+s.val) := by
  rw [head_paired (2*N) _ (high_even he)]
  let f := fun j : ℕ => highCut N x (j:ℤ) • pairedMode j
  have conv : (∑ j : Fin (2*N+1), f j.val) = ∑ j : Fin (N+1+N), f j.val := by
    rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range,show 2*N+1=N+1+N by omega]
  change (∑ j : Fin (2*N+1), f j.val) = _
  rw [conv,Fin.sum_univ_add]
  have low : (∑ j : Fin (N+1), f (Fin.castAdd N j).val)=0 := by
    apply Finset.sum_eq_zero;intro j _;simp [f,highCut_coeff,show ¬ N<j.val by omega]
  rw [low,zero_add]
  apply Finset.sum_congr rfl;intro j _
  simp [f,highCut_coeff,show N<N+1+j.val by omega]

private theorem pq_row_sq {n : ℕ} (a : Fin n → ℂ) (h : Fin n → ℝ) (i : ℕ) :
    positiveMass i*‖∑ j, a j*(h j:ℂ)‖^2 ≤
    (∑ j, (h j)^2)*(∑ j, 2*‖a j‖^2) := by
  have hw : positiveMass i≤2 := by unfold positiveMass;split <;> norm_num
  have hr : ‖∑ j, a j*(h j:ℂ)‖ ≤ ∑ j, |h j| *‖a j‖ := by
    apply (norm_sum_le _ _).trans_eq
    apply Finset.sum_congr rfl;intro j _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) hr 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |h j|) (fun j => ‖a j‖))
  calc
    _ ≤ 2*((∑ j, (h j)^2)*(∑ j, ‖a j‖^2)) := by
      exact mul_le_mul hw (by simpa only [sq_abs] using hsq) (sq_nonneg _) (by norm_num)
    _ = _ := by rw [←Finset.mul_sum];ring

private theorem head_sq_local (N : ℕ) (x : SeriesL2)
    (he : ∀ k : ℤ, k.natAbs≤N → x (-k)=x k) :
    ‖lowCut N x‖^2 = ∑ j : Fin (N+1), positiveMass j.val*‖x (j.val:ℤ)‖^2 := by
  have h : SeriesEven (lowCut N x) := by
    intro k;by_cases hk:k.natAbs≤N <;> simp [lowCut_coeff,hk,he]
  have eq : lowCut N (lowCut N x) = lowCut N x := by
    ext k;by_cases hk:k.natAbs≤N <;> simp [lowCut_coeff,hk]
  have hs:=head_sq h N
  rw [eq] at hs
  exact hs.trans (Finset.sum_congr rfl (fun j _ => by
    rw [lowCut_coeff,Int.natAbs_natCast,ite_eq_left (show j.val≤N by omega)]))

theorem pq_norm_of_mass (w : WaveCase) (bound : ℝ) (hb : 0≤bound) (hmass : pqMassSq w≤bound^2)
    (x : SeriesL2) (he : SeriesEven x) :
    ‖lowCut w.data.order (waveDefect w (highCut w.data.order x))‖ ≤ bound*‖highCut w.data.order x‖ := by
  let N:=w.data.order
  let y:=highCut N x
  let u:=lowCut (2*N) y
  let E:=waveDefect w y
  let a:=fun s : Fin N => x ((N+1+s.val:ℕ):ℤ)
  have hE (k : ℤ) (hk : k.natAbs≤N) : E (-k)=E k := by
    change y (-k)-seriesB (caseMatrix w) _ (D w y) (-k)=y k-seriesB (caseMatrix w) _ (D w y) k
    have hk' : k.natAbs≤w.data.order := hk
    simp only [seriesB_coeff,Int.natAbs_neg,dite_eq_left hk']
    exact congrArg (fun a : ℂ => a - _) ((high_even he : SeriesEven y) k)
  have hu : ‖u‖^2 = ∑ s : Fin N, 2*‖a s‖^2 := by
    have he':SeriesEven u:=low_even (high_even he)
    have hu' := norm_sq_high_supported (N:=N) (M:=N) he'
      (by intro k hk; simp [u,y,lowCut_coeff,highCut_coeff,not_lt.mpr hk])
      (by intro k hk; simp [u,lowCut_coeff,show ¬k.natAbs≤2*N by omega])
    rw [hu']
    apply Finset.sum_congr rfl
    intro s _
    change 2*‖lowCut (2*N) (highCut N x) ((N+1+s.val:ℕ):ℤ)‖^2 = _
    rw [lowCut_coeff,highCut_coeff]
    simp only [Int.natAbs_natCast,ite_eq_left (show N+1+s.val≤2*N by omega),
      ite_eq_left (show N<N+1+s.val by omega)]
    rfl
  have hrow (i : Fin (N+1)) : E (i.val:ℤ)=
      ∑ j : Fin N, a j*(pqValue w i (N+1+j.val):ℂ) := by
    have hloc := congrArg (fun z : SeriesL2 => z (i.val:ℤ)) (pq_locality w y)
    simp only [lowCut_coeff,Int.natAbs_natCast,ite_eq_left (show i.val≤w.data.order by have hi:=i.isLt;omega)] at hloc
    change E (i.val:ℤ)=waveDefect w u (i.val:ℤ) at hloc
    rw [hloc,show u=∑ j : Fin N, a j • pairedMode (N+1+j.val) from band_expand N x he,
      map_sum,sum_read]
    apply Finset.sum_congr rfl;intro j _
    rw [map_smul];change a j*waveDefect w (pairedMode (N+1+j.val)) i.val=_
    rw [pq_paired_entry w i _ (by dsimp [N];omega)]
  have hrowBound (i : Fin (N+1)) :
      positiveMass i.val*‖E (i.val:ℤ)‖^2 ≤
      (∑ j : Fin N, (pqValue w i (N+1+j.val))^2)*‖u‖^2 := by
    rw [hrow,hu];exact pq_row_sq a _ _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mp
  rw [mul_pow,head_sq_local N E hE]
  calc
    _ ≤ ∑ i : Fin (N+1), (∑ j : Fin N, (pqValue w i (N+1+j.val))^2)*‖u‖^2 :=
      Finset.sum_le_sum (fun i _ => hrowBound i)
    _ = pqMassSq w * ‖u‖^2 := by rw [←Finset.sum_mul];rfl
    _ ≤ _ := mul_le_mul hmass (pow_le_pow_left₀ (norm_nonneg _) (norm_low_le _ _) _) (sq_nonneg _) (sq_nonneg _)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
