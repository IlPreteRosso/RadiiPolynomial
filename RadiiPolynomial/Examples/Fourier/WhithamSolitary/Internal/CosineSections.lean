import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CutNorm
import Mathlib.Data.Int.Interval
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open scoped BigOperators

def SeriesEven (x : SeriesL2) : Prop := ∀ k : ℤ, x (-k)=x k
def SeriesReal (x : SeriesL2) : Prop := ∀ k : ℤ, (x k).im=0

theorem even_abs {x : SeriesL2} (h : SeriesEven x) (k : ℤ) : x (k.natAbs:ℤ)=x k := by
  cases k with
  | ofNat n => rfl
  | negSucc n => exact (h (Int.negSucc n))

private theorem even_range {G : Type*} [AddCommMonoid G] (N : ℕ) (f : ℤ→G) (he : ∀ k, f (-k)=f k) :
    ∑ k∈Finset.Icc (-(N:ℤ)) N, f k =
      f 0 + ∑ k∈Finset.range N, (f ((k:ℤ)+1)+f ((k:ℤ)+1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have lo : -((n+1:ℕ):ℤ) ∉ Finset.Icc (-(n:ℤ)) n := by simp
    have hi : ((n+1:ℕ):ℤ) ∉ insert (-((n+1:ℕ):ℤ)) (Finset.Icc (-(n:ℤ)) n) := by simp; omega
    have eq : Finset.Icc (-((n+1:ℕ):ℤ)) ((n+1:ℕ):ℤ) =
      insert ((n+1:ℕ):ℤ) (insert (-((n+1:ℕ):ℤ)) (Finset.Icc (-(n:ℤ)) n)) := by
      ext k;simp;omega
    rw [eq,Finset.sum_insert hi,Finset.sum_insert lo,he,ih,Finset.sum_range_succ]
    push_cast;abel

def positiveMass (j : ℕ) : ℝ := if j=0 then 1 else 2

theorem modeMass_sq (j : ℕ) : modeMass j^2=positiveMass j := by
  unfold modeMass positiveMass;split_ifs <;> norm_num

theorem head_sq {x : SeriesL2} (hx : SeriesEven x) (N : ℕ) :
    ‖lowCut N x‖^2 = ∑ j : Fin (N+1), positiveMass j.val*‖x (j.val:ℤ)‖^2 := by
  rw [norm_sq_series,tsum_eq_sum (s:=Finset.Icc (-(N:ℤ)) N)]
  · calc
      _ = ∑ k ∈ Finset.Icc (-(N:ℤ)) N, ‖x k‖^2 := by
        apply Finset.sum_congr rfl;intro k hk
        rw [lowCut_coeff,ite_eq_left (by have hh:=Finset.mem_Icc.mp hk;omega : k.natAbs≤N)]
      _ = _ := by
        rw [even_range N _ (fun k => by rw [hx k]),Fin.sum_univ_succ]
        simp only [Fin.val_zero,Nat.cast_zero,positiveMass,ite_true,one_mul,Fin.val_succ,
          Nat.add_one_ne_zero,ite_false,Nat.cast_add,Nat.cast_one,two_mul]
        exact congrArg (fun z : ℝ => ‖x 0‖^2+z)
          (Fin.sum_univ_eq_sum_range (fun k : ℕ => ‖x ((k:ℤ)+1)‖^2+‖x ((k:ℤ)+1)‖^2) N).symm
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    simp [lowCut_coeff,show ¬ k.natAbs≤N by omega]

theorem head_paired (N : ℕ) (x : SeriesL2) (hx : SeriesEven x) :
    lowCut N x = ∑ j : Fin (N+1), x (j.val:ℤ) • pairedMode j.val := by
  ext k
  rw [lowCut_coeff,sum_read]
  simp only [FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,pairedMode_coeff,mul_ite,mul_one,mul_zero]
  by_cases h:k.natAbs≤N
  · let i:Fin (N+1):=⟨k.natAbs,by omega⟩
    have he (j:Fin (N+1)) : k.natAbs=j.val ↔ i=j := by change i.val=j.val ↔ _;exact Fin.ext_iff.symm
    simp only [ite_eq_left h,he,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    exact (even_abs hx k).symm
  · have he (j : Fin (N+1)) : k.natAbs≠j.val := by omega
    simp [h,he]

theorem low_even {N : ℕ} {x : SeriesL2} (hx : SeriesEven x) : SeriesEven (lowCut N x) := by
  intro k;simp [lowCut_coeff,hx k]
theorem high_even {N : ℕ} {x : SeriesL2} (hx : SeriesEven x) : SeriesEven (highCut N x) := by
  intro k;simp [highCut_coeff,hx k]

theorem norm_low_le (N : ℕ) (x : SeriesL2) : ‖lowCut N x‖≤‖x‖ := by
  have h := cut_sq N x
  nlinarith [norm_nonneg x,norm_nonneg (lowCut N x),sq_nonneg ‖highCut N x‖]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
