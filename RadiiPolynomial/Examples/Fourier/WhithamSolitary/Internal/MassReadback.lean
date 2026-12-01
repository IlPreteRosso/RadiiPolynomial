import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.MomentKernels
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary
open scoped BigOperators

def clipped (N : ℕ) (v : Array ℤ) (m : ℤ) := if m.natAbs≤N then v[(m+N).toNat]?.getD 0 else 0

theorem table_window (v : Array ℤ) (N d : ℕ) (hs : v.size=2*N+1) (hn : 2*N<4096) (m : ℤ) :
    (placedTable v N d).coeff m = ((clipped N v m:ℤ):ℂ)/(d:ℂ) := by
  rw [table_read]
  by_cases h : m.natAbs≤N
  · have he : 0≤m+N ∧ (m+N).toNat<4096 := by omega
    simp only [ite_eq_left he,clipped,ite_eq_left h]
  · simp only [clipped,ite_eq_right h,Int.cast_zero,zero_div]
    split_ifs with hh
    · have ho : ¬(m+N).toNat<v.size := by omega
      simp [Array.getElem?_eq_none (Nat.le_of_not_gt ho)]
    · rfl

theorem checked_moment_at (w : WaveCase) (k : Power) (i : ℤ) :
    (composedMoment (archiveW w) (band w.data) (centerCoeff w.data) k).coeff i =
      (momentAt w (powerIndex k) i:ℂ)/((weightDen w:ℂ)*(w.ud:ℂ)) := by
  rw [packed_moment_is_kernel]
  let q:=powerIndex k
  have hv:=actual_moments_checked w q
  rw [MomentData.valid,Bool.and_eq_true] at hv
  have hs:=(of_decide_eq_true hv.1).1
  have hn:=retained_order w
  have sz : (momentData w q.val).coeff.size=2*(2*w.data.order)+1 := by omega
  have hnum := table_window (momentData w q.val).coeff _ ((weightDen w)*w.ud) sz (by omega) i
  simpa only [clipped,momentAt,q,Nat.cast_mul,Nat.cast_ofNat] using hnum

theorem archiveW_at (w : WaveCase) (i : ℤ) : (archiveW w).coeff i =
    (rawMode w.data.order (weightData w) i:ℂ)/(weightDen w:ℂ) := by
  rw [archiveW,storedKernel,coeff_kernel]
  simp only [Finset.mem_Icc]
  by_cases hi : i.natAbs≤w.data.order
  · simp only [ite_eq_left (show -(w.data.order:ℤ)≤ i ∧ i≤w.data.order by omega),pow_zero,one_mul]
  · simp [rawMode,hi,show ¬ (-(w.data.order:ℤ) ≤ i ∧ i ≤ w.data.order) by omega]

def intBandMass (N : ℕ) (f : ℤ → ℤ) : ℕ :=
  ((List.range (2*N+1)).map (fun (i : ℕ) => (f ((i:ℤ)-N)).natAbs)).sum

theorem bandMass (A : Kernel) (N : ℕ) (D : ℝ) (hD : 0<D) (v : ℤ → ℤ)
    (hc : ∀ i : ℤ, A.coeff i=(v i:ℂ)/(D:ℂ)) (hv : ∀ i : ℤ, N < i.natAbs → v i=0) :
    kernelMass A=(intBandMass N v:ℝ)/D := by
  have hs : A.coeff.support ⊆ Finset.Icc (-(N:ℤ)) N := by
    intro i hi
    apply Finset.mem_Icc.mpr
    by_contra! he
    have ho : N < i.natAbs := by omega
    have hz := Finsupp.mem_support_iff.mp hi
    rw [hc,hv i ho,Int.cast_zero,zero_div] at hz
    exact hz rfl
  have expand : kernelMass A = ∑ i ∈ Finset.Icc (-(N:ℤ)) N, ‖A.coeff i‖ :=
    Finset.sum_subset hs (fun i _ hn => by change ‖A.coeff i‖=0;rw [Finsupp.notMem_support_iff.mp hn,norm_zero])
  rw [expand,Int.Icc_eq_finset_map,Finset.sum_map]
  have m : ((N:ℤ)+1 - -(N:ℤ)).toNat = 2*N+1 := by omega
  rw [m,intBandMass]
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl;intro i _
  change ‖A.coeff (-(N:ℤ)+i)‖=_
  rw [hc,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD,Complex.norm_intCast]
  congr 1
  rw [show -(N:ℤ)+i=(i:ℤ)-N by omega]
  generalize v ((i:ℤ)-N)=z
  cases z with
  | ofNat k => simp
  | negSucc k => simp [Int.natAbs];rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) k])];ring

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
