import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.ExceptionBox
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.DerivativeResponse
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.ParameterAction

/-! The exceptional head polynomial acts in the same Banach algebra
as the snapped derivative and the regenerated chart. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open Box RadiiPolynomial RadiiPolynomial.lpOneAlg BigOperators
set_option maxRecDepth 4096

theorem abs_bound_iff (s : ℤ) (r : ℕ) : s.natAbs≤r ↔ -(r:ℤ)≤s ∧ s≤r := by
  rw [← abs_le,Int.abs_eq_natAbs]
  exact_mod_cast (Iff.rfl : s.natAbs≤r ↔ s.natAbs≤r)

private theorem shifted_nat_eq (o : ℕ) (k : ℤ) (h : -(o:ℤ) ≤ k) :
    (((k+o).toNat:ℕ):ℤ) - o = k := by
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ k+o), add_sub_cancel_right]

theorem rawDeriv_out (k j : ℕ) (n m : ℤ) (h : 50<n.natAbs ∨ 50<m.natAbs) :
    rawDerivAt k j n m=0 := by
  have hnm : ¬(n=0 ∧ m=0) := by
    rintro ⟨rfl,rfl⟩
    simp at h
  rcases h with hn | hm
  · simp [rawDerivAt,derivativeCoeff,not_le_of_gt hn,hnm]
  · simp [rawDerivAt,derivativeCoeff,not_le_of_gt hm,hnm]

private theorem realize_plane_exact (o : ℕ) (ho : 2*o<149) (f : ℤ → ℤ → ℤ)
    (hf : ∀ n m, o<n.natAbs ∨ o<m.natAbs → f n m=0) (k n m : ℤ) :
    toRealSeq (realizedShift (0,(o:ℤ),(o:ℤ))
      (arrayPoly 149 (exceptionPlaneArray (2*o) (fun a b => f ((a:ℤ)-o) ((b:ℤ)-o))))) (k,n,m) =
      if k=0 then (f n m:ℂ) else 0 := by
  have hs (a : ℕ) (ha : 2*o<a) : o<((a:ℤ)-o).natAbs := by
    have hx := Int.natAbs_of_nonneg (show 0≤(a:ℤ)-o by omega)
    omega
  have H := exception_plane_coeff o ho (fun a b => f ((a:ℤ)-o) ((b:ℤ)-o))
    (fun a b hh => hf _ _ (hh.imp (hs a) (hs b))) k n m
  rw [H]
  by_cases hk : k=0
  · rw [ite_eq_left hk]
    by_cases hn : n.natAbs≤o ∧ m.natAbs≤o
    · have ha := (abs_bound_iff _ _).mp hn.1
      have hb := (abs_bound_iff _ _).mp hn.2
      rw [ite_eq_left ⟨hk,ha.1,ha.2,hb.1,hb.2⟩,
        shifted_nat_eq _ _ ha.1,shifted_nat_eq _ _ hb.1]
    · have he : ¬(k=0 ∧ -(o:ℤ)≤n ∧ n≤o ∧ -(o:ℤ)≤m ∧ m≤o) := by
        rintro ⟨_,hn₁,hn₂,hm₁,hm₂⟩
        exact hn ⟨(abs_bound_iff _ _).mpr ⟨hn₁,hn₂⟩,(abs_bound_iff _ _).mpr ⟨hm₁,hm₂⟩⟩
      rw [ite_eq_right he,hf _ _ (by omega),Int.cast_zero]
  · rw [ite_eq_right hk,ite_eq_right (fun h => hk h.1)]

private theorem excInverseRealized (i k : ℕ) :
    realizedShift (0,24,24) (excA i k) = inverseParamRow i k := by
  apply ext_toRealSeq
  funext x
  rcases x with ⟨a,n,m⟩
  rw [inverseParamRow_flattened]
  apply realize_plane_exact 24 (by decide)
  intro n m h
  have hh : ¬(i ≤ 20 ∧ k ≤ 20 ∧ n.natAbs ≤24 ∧ m.natAbs ≤24) := by omega
  rw [inverseInt,inverseCoefficient,ite_eq_right hh]
  unfold snap
  rw [zero_mul,zero_add]
  apply Int.floor_eq_iff.mpr
  norm_num

theorem excDerivativeRealized (k j : ℕ) (hj : j≤20) :
    realizedShift (0,50,50) (excD k j) =
      (derivativeDenom:ℂ) • projectRow (k:ℤ) (rawJacColumn j) := by
  apply ext_toRealSeq
  funext x
  rcases x with ⟨a,n,m⟩
  have h := realize_plane_exact 50 (by decide) (rawDerivAt k j) (rawDeriv_out k j) a n m
  change toRealSeq (realizedShift (0,50,50) (excD k j)) _ = _ at h
  rw [h,toRealSeq_smul,Pi.smul_apply,projectRow_coeff,rawJacColumn_coeff _ hj,Int.natAbs_natCast]
  by_cases ha : a=0
  · rw [ite_eq_left ha,ite_eq_left ha,smul_eq_mul,mul_div_cancel₀]
    norm_num [derivativeDenom,scale]
  · rw [ite_eq_right ha,ite_eq_right ha,smul_zero]

def exceptionalRow (e : Fin 8) (i : ℕ) : Family :=
  realizedShift (0,74,74) (excE e i)

theorem exceptionalRow_coeff (e : Fin 8) (i : ℕ) (k n m : ℤ) :
    toRealSeq (exceptionalRow e i) (k,n,m) =
      if k=0 then (exceptionCoeff e i n m:ℂ) else 0 := by
  apply realize_plane_exact 74 (by decide)
  intro n m h
  have hh : ¬(i ≤20 ∧ n.natAbs ≤74 ∧ m.natAbs ≤74) := by omega
  rw [exceptionCoeff,ite_eq_right hh]

private theorem shift_single_unit (d : ℤ) :
    realizedShift (0,74,74) (AddMonoidAlgebra.single (0,74,74) d) = (d:ℂ) • (1:Family) := by
  rw [realizedShift_single]
  change single (0:Grid) (d:ℂ) = _
  rw [single_smul, ←one_eq_single_zero]

theorem exceptionalRow_eq (e : Fin 8) (i : Fin 21) (hj : actualJ e≤20) :
    exceptionalRow e i =
      ((if (i:ℕ)=actualJ e then defectDenom else 0 : ℤ):ℂ) • (1:Family) -
        ∑ k ∈ Finset.range 21, inverseParamRow i k *
          ((derivativeDenom:ℂ) • projectRow (k:ℤ) (rawJacColumn (actualJ e))) := by
  rw [exceptionalRow,← exceptional_box_identity e i,excEq]
  have hshift (a b : Poly3) : realizedShift (0,74,74) (a-b) =
    realizedShift (0,74,74) a - realizedShift (0,74,74) b := by
    simp only [realizedShift,map_sub,mul_sub]
  rw [hshift,excDelta,shift_single_unit]
  congr 1
  simp only [realizedShift,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change realizedShift (0,74,74) (excA i k * excD k (actualJ e)) = _
  have ho : ((0,74,74):Grid) = ((0,24,24):Grid)+((0,50,50):Grid) := rfl
  rw [ho,realizedShift_mul,excInverseRealized,excDerivativeRealized _ _ hj]

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
