import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.KernelRepresentation
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.TailMomentData
noncomputable section
open scoped Polynomial BigOperators
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open Polynomial RadiiPolynomial.PackedPolynomial

def laurentLift : ℤ[X] →+* Kernel :=
  Polynomial.toLaurent.comp (Polynomial.mapRingHom (Int.castRingHom ℂ))

theorem lift_coeff_nat (p : ℤ[X]) (n : ℕ) : (laurentLift p).coeff (n:ℤ)=(p.coeff n:ℂ) := by
  change (Polynomial.toLaurent (p.map (Int.castRingHom ℂ))).coeff (n:ℤ)=_
  rw [LaurentPolynomial.coeff_toLaurent]
  change Finsupp.mapDomain Nat.castEmbedding _ (Nat.castEmbedding n)=_
  rw [Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective]
  exact Polynomial.coeff_map (Int.castRingHom ℂ) n

theorem lift_coeff_neg (p : ℤ[X]) (i : ℤ) (hi : i<0) : (laurentLift p).coeff i=0 := by
  change (Polynomial.toLaurent (p.map (Int.castRingHom ℂ))).coeff i=_
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨n,hn⟩
  change (n:ℤ)=i at hn;omega

def placed (p : ℤ[X]) (off : ℕ) (d : ℕ) : Kernel :=
  ((d:ℂ)⁻¹) • (laurentLift p * LaurentPolynomial.T (-(off:ℤ)))

theorem placed_coeff (p : ℤ[X]) (off d : ℕ) (i : ℤ) :
    (placed p off d).coeff i = if 0≤ i+off then (p.coeff (i+off).toNat:ℂ)/(d:ℂ) else 0 := by
  rw [placed,AddMonoidAlgebra.coeff_smul_apply,LaurentPolynomial.T,
    AddMonoidAlgebra.coeff_mul_single_apply,neg_neg,mul_one,smul_eq_mul]
  by_cases h : 0≤ i+off
  · have he := lift_coeff_nat p (i+off).toNat
    rw [Int.toNat_of_nonneg h] at he
    rw [ite_eq_left h,he];ring
  · rw [ite_eq_right h,lift_coeff_neg _ _ (by omega),mul_zero]

theorem placed_product (p q : ℤ[X]) (i j a b : ℕ) :
    placed p i a * placed q j b = placed (p*q) (i+j) (a*b) := by
  unfold placed
  rw [smul_mul_smul_comm,map_mul,Nat.cast_add,neg_add, LaurentPolynomial.T_add,Nat.cast_mul,mul_inv_rev]
  rw [mul_comm ((b:ℂ)⁻¹) ((a:ℂ)⁻¹)]
  rw [mul_mul_mul_comm]

def placedTable (a : Array ℤ) (off den : ℕ) : Kernel := placed (table a 0 12).poly off den

theorem table_read (a : Array ℤ) (off den : ℕ) (i : ℤ) :
    (placedTable a off den).coeff i =
      if 0≤ i+off ∧ (i+off).toNat<4096 then (a[(i+off).toNat]?.getD 0:ℂ)/(den:ℂ) else 0 := by
  rw [placedTable,placed_coeff,table_coeff,zero_add]
  by_cases h:0≤ i+off <;> by_cases hn:(i+off).toNat<4096 <;>
    simp [h,hn]

theorem checked_table_product (left right result : Array ℤ) (a b da db : ℕ)
    (hv : checkedRow left right result 12 600=true) :
    placedTable left a da * placedTable right b db = placedTable result (a+b) (da*db) := by
  obtain ⟨hr,hz⟩ := of_decide_eq_true hv
  have eq := (rowDifference left right result 12).zero_of_check 600 hr hz
  change (table left 0 12).poly*(table right 0 12).poly +
    C (-1) * (table result 0 12).poly=0 at eq
  simp only [map_neg,map_one,neg_one_mul] at eq
  have prodEq := sub_eq_zero.mp (by simpa [sub_eq_add_neg] using eq :
    (table left 0 12).poly*(table right 0 12).poly-(table result 0 12).poly=0)
  rw [placedTable,placedTable,placedTable,placed_product,prodEq]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
