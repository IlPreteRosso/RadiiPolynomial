import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CellSeries
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open scoped BigOperators ENNReal

def readMode (i : ℤ) : SeriesL2 →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 i

def basisMode (k : ℤ) : SeriesL2 := lp.single 2 k (1:ℂ)
@[simp] theorem basisMode_coeff (k l : ℤ) : basisMode k l = if l=k then 1 else 0 := by
  by_cases h:l=k
  · subst l;simpa only [basisMode,ite_true] using lp.single_apply_self (E:=fun _ : ℤ => ℂ) 2 k 1
  · rw [ite_eq_right h];exact lp.single_apply_ne 2 k 1 h

def pairedMode (i : ℕ) : SeriesL2 :=
  basisMode i + (if i=0 then 0 else basisMode (-(i:ℤ)))

theorem pairedMode_coeff (i : ℕ) (k : ℤ) :
    pairedMode i k = if k.natAbs=i then 1 else 0 := by
  by_cases h:i=0
  · subst i;simp [pairedMode]
  · rw [pairedMode,ite_eq_right h]
    change basisMode i k + basisMode (-(i:ℤ)) k=_
    rw [basisMode_coeff,basisMode_coeff]
    by_cases hp:k=(i:ℤ)
    · subst k;simp [h]
    · by_cases hm:k= -(i:ℤ)
      · subst k;simp [h]
      · simp [hp,hm,show k.natAbs≠i by omega]

theorem sum_read {ι : Type*} (s : Finset ι) (f : ι → SeriesL2) (i : ℤ) :
    (∑ r∈s,f r) i=∑ r∈s, f r i :=
  map_sum (readMode i) f s

def headColumn {N : ℕ} (B : Matrix (Fin (N+1)) (Fin (N+1)) ℚ) (j : Fin (N+1)) : SeriesL2 :=
  ∑ i : Fin (N+1), (B i j:ℂ) • pairedMode i.val

theorem headColumn_coeff {N : ℕ} (B : Matrix (Fin (N+1)) (Fin (N+1)) ℚ) (j : Fin (N+1)) (k : ℤ) :
    headColumn B j k=if h : k.natAbs≤N then (B ⟨k.natAbs,by omega⟩ j:ℂ) else 0 := by
  unfold headColumn;rw [sum_read]
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,pairedMode_coeff,mul_ite,mul_one,mul_zero]
  split
  next h =>
    let i : Fin (N+1):=⟨k.natAbs,by omega⟩
    have he (l : Fin (N+1)) : k.natAbs=l.val ↔ i=l := by change i.val=l.val ↔ _;exact Fin.ext_iff.symm
    simp [he,i]
  next h =>
    apply Finset.sum_eq_zero;intro i _
    exact ite_eq_right (by omega : ¬ k.natAbs=i.val)

def finiteB {N : ℕ} (B : Matrix (Fin (N+1)) (Fin (N+1)) ℚ) : SeriesL2 →L[ℂ] SeriesL2 :=
  ∑ j : Fin (N+1), (readMode j.val).smulRight (headColumn B j)

theorem finiteB_coeff {N : ℕ} (B : Matrix (Fin (N+1)) (Fin (N+1)) ℚ) (x : SeriesL2) (k : ℤ) :
    finiteB B x k = if h : k.natAbs≤N then ∑ j, (B ⟨k.natAbs,by omega⟩ j:ℂ)*x (j.val:ℤ) else 0 := by
  simp only [finiteB,sum_apply,sum_read,ContinuousLinearMap.smulRight_apply,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,headColumn_coeff]
  have read (i : ℤ) (v : SeriesL2) : readMode i v = v i := rfl
  split_ifs <;> simp [read,mul_comm]

def highMask (N : ℕ) (k : ℤ) : ℂ := if N<k.natAbs then 1 else 0
private theorem highMask_le (N : ℕ) (k : ℤ) : ‖highMask N k‖≤1 := by unfold highMask;split <;> simp

def highCut (N : ℕ) : SeriesL2 →L[ℂ] SeriesL2 := diagonalOperator (highMask N) 1 zero_le_one (highMask_le N)

@[simp] theorem highCut_coeff (N : ℕ) (x : SeriesL2) (k : ℤ) : highCut N x k=if N<k.natAbs then x k else 0 := by
  rw [highCut,diagonalOperator_coeff,highMask]
  split <;> simp

def signedWeight {N : ℕ} (W : Fin (N+1) → ℝ) (k : ℤ) : ℂ :=
  if h : k.natAbs≤N then (W ⟨k.natAbs,by omega⟩:ℂ) else 0

def seriesB {N : ℕ} (B : Matrix (Fin (N+1)) (Fin (N+1)) ℚ) (W : Fin (N+1) → ℝ) :
    SeriesL2 →L[ℂ] SeriesL2 :=
  finiteB B + (highCut N).comp (multSeries (Finset.Icc (-(N:ℤ)) N) (signedWeight W))

theorem seriesB_coeff {N : ℕ} (B : Matrix (Fin (N+1)) (Fin (N+1)) ℚ) (W : Fin (N+1) → ℝ)
    (x : SeriesL2) (k : ℤ) :
    seriesB B W x k = if h : k.natAbs≤N then ∑ j, (B ⟨k.natAbs,by omega⟩ j:ℂ)*x (j.val:ℤ)
      else ∑ r ∈ Finset.Icc (-(N:ℤ)) N, signedWeight W r*x (k-r) := by
  change finiteB B x k + highCut N _ k = _
  rw [finiteB_coeff,highCut_coeff]
  by_cases h:k.natAbs≤N <;> simp [h,show (N<k.natAbs) ↔ ¬ k.natAbs≤N by omega,multSeries_coeff]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
