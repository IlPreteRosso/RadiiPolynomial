import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.DerivativeBox
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.CenteredData
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.BetaRealize
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.DerivativeTransfer

/-! The derivative checker uses a shorter radix than the cubic checker.
The two encodings realize the same snapped center and exact beta. -/

noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open Box RadiiPolynomial RadiiPolynomial.lpOneAlg
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private theorem outside_rect_zero {f : Poly3} {bounds i : Index} (h : Rect f bounds)
    (hi : ¬(i.1≤bounds.1 ∧ i.2.1≤bounds.2.1 ∧ i.2.2≤bounds.2.2)) :
    f.coeff i = 0 := by
  by_contra! hh
  exact hi (h _ (Finsupp.mem_support_iff.mpr hh))

private theorem center_array_at_box (w : ℕ) (i : Index)
    (hk : i.1≤40) (hn : i.2.1≤48) (hm : i.2.2≤48)
    (hw : w=101 ∨ w=149) :
    (if w=101 then dCenter else centerArray)[address w i]?.getD 0 =
      centerInt ((i.1:ℤ)-20) ((i.2.1:ℤ)-24) ((i.2.2:ℤ)-24) := by
  rcases hw with rfl | rfl
  · have hi : address 101 i < dSlot 40 48 48+1 := by
      change i.2.1+101*(i.2.2+101*i.1)<48+101*(48+101*40)+1
      omega
    have hc : dCoords (address 101 i)=i :=
      unaddress_address (by decide) i (by omega) (by omega)
    simp [dCenter,hi,hc,hn,hm]
  · have hi : address 149 i < rawSlot 40 48 48+1 := by
      change i.2.1+149*(i.2.2+149*i.1)<48+149*(48+149*40)+1
      omega
    have hc : rawCoords (address 149 i)=i :=
      unaddress_address (by decide) i (by omega) (by omega)
    simp [centerArray,hi,hc,hn,hm]

private theorem eq_of_rect_coeff {a b : Poly3} {bounds : Index}
    (ha : Rect a bounds) (hb : Rect b bounds)
    (h : ∀ p : Index, p.1≤bounds.1 ∧ p.2.1≤bounds.2.1 ∧ p.2.2≤bounds.2.2 →
      a.coeff p=b.coeff p) : a=b := by
  apply AddMonoidAlgebra.coeff_injective
  ext p
  by_cases hp : p.1≤bounds.1 ∧ p.2.1≤bounds.2.1 ∧ p.2.2≤bounds.2.2
  · exact h p hp
  · exact (outside_rect_zero ha hp).trans (outside_rect_zero hb hp).symm

attribute [local irreducible] dCenter centerArray

theorem centerD3_eq_center3 : centerD3 = rawCenter3 := by
  refine eq_of_rect_coeff centerD_rect center_rect ?_
  intro p h
  change p.1≤40 ∧ p.2.1≤48 ∧ p.2.2≤48 at h
  have h₁ : p ∈ carryBox 101 := ⟨by omega,by omega⟩
  have h₂ : p ∈ carryBox 149 := ⟨by omega,by omega⟩
  rw [centerD3,show rawCenter3 = arrayPoly 149 centerArray from rfl,
    arrayPoly_coeff_at (by decide),ite_eq_left h₁,
    arrayPoly_coeff_at (by decide),ite_eq_left h₂]
  have he := center_array_at_box 101 p h.1 h.2.1 h.2.2 (Or.inl rfl)
  have hf := center_array_at_box 149 p h.1 h.2.1 h.2.2 (Or.inr rfl)
  simpa only [ite_true,ite_eq_right (by decide : ¬(149:ℕ)=101)] using he.trans hf.symm

private theorem beta_width_data :
    ∀ n m : Fin 5, dBeta[dSlot 0 n m]?.getD 0 = betaArray[rawSlot 0 n m]?.getD 0 := by native_decide

attribute [local irreducible] dBeta betaArray

theorem betaD3_eq_beta3 : betaD3 = rawBeta3 := by
  refine eq_of_rect_coeff betaD_rect beta_rect ?_
  rintro ⟨k,n,m⟩ h
  change k≤0 ∧ n≤4 ∧ m≤4 at h
  have hk : k=0 := Nat.eq_zero_of_le_zero h.1
  subst k
  have hc : (0,n,m) ∈ carryBox 101 := by change n<101 ∧ m<101; omega
  have hd : (0,n,m) ∈ carryBox 149 := by change n<149 ∧ m<149; omega
  rw [betaD3,show rawBeta3 = arrayPoly 149 betaArray from rfl,
    arrayPoly_coeff_at (by decide),ite_eq_left hc,arrayPoly_coeff_at (by decide),ite_eq_left hd]
  exact beta_width_data ⟨n,by omega⟩ ⟨m,by omega⟩

private theorem scalarShiftMul (o : Grid) (s : ℤ) (x : Poly3) :
    realizedShift o (AddMonoidAlgebra.single 0 s*x) = (s:ℂ) • realizedShift o x := by
  have he : realizedShift 0 (AddMonoidAlgebra.single (0:Index) s) = (s:ℂ) • (1:Family) := by
    rw [realizedShift_single,one_eq_single_zero]
    change single (0:Grid) (s:ℂ) = (s:ℂ) • familyAtom 0
    rw [single_smul]
  calc
    _ = realizedShift (0+o) (AddMonoidAlgebra.single 0 s*x) := by rw [zero_add]
    _ = _ := by rw [realizedShift_mul,he,smul_mul_assoc,one_mul]

theorem multiplierTable_realizes :
    realizedShift (40,50,50) multiplierTable3 =
      (derivativeDenom:ℂ) • multiplier snapApproximation := by
  rw [← multiplier_box_identity]
  have h := show multiplierExpression3 =
    betaD3 * (AddMonoidAlgebra.single ((40,48,48):Index) (scale^2) +
      AddMonoidAlgebra.single 0 (-3)*(centerD3*centerD3)) from rfl
  rw [h,betaD3_eq_beta3,centerD3_eq_center3]
  have hoff : ((40,50,50):Grid) = (0,2,2)+(40,48,48) := rfl
  rw [hoff,realizedShift_mul,betaChart_realizes beta_rect,realizedShift_add,
    realizedShift_single,scalarShiftMul]
  have hse : natGrid (40,48,48)-(40,48,48) = (0:Grid) := rfl
  have hprod : realizedShift (40,48,48) (rawCenter3*rawCenter3) =
      (((scale:ℂ)•snapApproximation)^2) := by
    have ho : ((40,48,48):Grid)=(20,24,24)+(20,24,24) := rfl
    rw [ho,realizedShift_mul,rawCenter_realizes,pow_two]
  rw [hse,single_smul (0:Grid) ((scale^2:ℤ):ℂ),← one_eq_single_zero,hprod,multiplier]
  simp only [derivativeDenom,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_ofNat,
    Algebra.smul_def,map_mul,map_pow,map_neg,map_ofNat]
  ring

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
