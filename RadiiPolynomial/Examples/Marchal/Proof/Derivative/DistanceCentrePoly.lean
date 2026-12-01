import RadiiPolynomial.Examples.Marchal.Proof.Derivative.EvenParameterPairing
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ChebGridReadback
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DistanceGridModel

/-! The distance polynomials are the actual positive time coefficients
of the parameter-evaluated regenerated centre. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg Polynomial Polynomial.Chebyshev
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

private def positiveIndex : ℕ ↪ ℤ :=
  ⟨fun n => (n:ℤ)+1, by
    intro i j h
    change (i:ℤ)+1=(j:ℤ)+1 at h
    omega⟩

private theorem icc_eq_shifted_range (N : ℕ) :
    Finset.Icc (1:ℤ) (N:ℤ) = (Finset.range N).map positiveIndex := by
  ext x
  constructor
  · intro hx
    have hi := Finset.mem_Icc.mp hx
    exact Finset.mem_map.mpr ⟨(x-1).toNat,Finset.mem_range.mpr (by omega),by
      change (((x-1).toNat:ℕ):ℤ)+1=x
      omega⟩
  · intro hx
    obtain ⟨n,hn,he⟩ := Finset.mem_map.mp hx
    have hn' := Finset.mem_range.mp hn
    change (n:ℤ)+1=x at he
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

theorem parameterValue_even_cheb_fin (θ : ℝ) (N : ℕ) (f : ℤ→ℂ)
    (hEven : ∀ n : ℤ, n.natAbs ≤ N → f (-n)=f n) :
    parameterValue θ (paramSynth N f) =
      ∑ n : Fin (N+1), (if n.val=0 then (1:ℂ) else 2)*f (n.val:ℤ)*
        (T ℂ (n.val:ℤ)).eval (Real.cos θ:ℂ) := by
  let g : ℕ→ℂ := fun n =>
    (if n=0 then (1:ℂ) else 2)*f (n:ℤ)*(T ℂ (n:ℤ)).eval (Real.cos θ:ℂ)
  change parameterValue θ (paramSynth N f)=∑ n : Fin (N+1), g n.val
  rw [parameterValue_even_cheb θ N f hEven,icc_eq_shifted_range,Finset.sum_map,
    Fin.sum_univ_eq_sum_range g,Finset.sum_range_succ']
  have h0 : g 0=f 0 := by simp [g]
  have hs (n : ℕ) : g (n+1)=
      2*f (positiveIndex n)*(T ℂ (positiveIndex n)).eval (Real.cos θ:ℂ) := by
    change g (n+1)=2*f ((n:ℤ)+1)*(T ℂ ((n:ℤ)+1)).eval (Real.cos θ:ℂ)
    simp [g,Nat.cast_succ]
  simp only [h0,hs]
  ac_rfl

theorem eval_T_monomials (n : Fin 21) (s : ℝ) :
    (T ℂ (n.val:ℤ)).eval (s:ℂ) =
      ∑ m : Fin 21, (((chebMonomials[n.val]!)[m.val]! : ℤ):ℂ)*(s:ℂ)^m.val := by
  have hd : (T ℂ (n.val:ℤ)).natDegree<21 := by
    rw [natDegree_T,Int.natAbs_natCast]
    exact n.isLt
  rw [eval_eq_sum_range' hd (s:ℂ),←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro m _
  rw [←map_T (Int.castRingHom ℂ) (n.val:ℤ), coeff_map,chebMonomial_coeff]
  rfl

private theorem distanceCoeff_sum (k : Fin 71) (m : Fin 21) :
    (distanceMonomials[k.val]!)[m.val]! =
      ∑ n : Fin 21,
        let (a,b) := center 9 k.val n.val
        let c := (if n.val=0 then (1:ℤ) else 2)*(chebMonomials[n.val]!)[m.val]!
        (c*a,c*b) := by
  have hf (xs : List (Fin 21)) (f : Fin 21 → ℤ×ℤ) (x : ℤ×ℤ) :
      xs.foldl (fun a n => a+f n) x = x+(xs.map f).sum := by
    induction xs generalizing x with
    | nil => simp
    | cons n ns ih => simp [ih,add_assoc]
  let entry (k : Fin 71) (m n : Fin 21) : ℤ×ℤ :=
    let (a,b) := center 9 k.val n.val
    let c := (if n.val=0 then (1:ℤ) else 2)*(chebMonomials[n.val]!)[m.val]!
    (c*a,c*b)
  have hRow : distanceMonomials[k.val]! =
      Array.ofFn (fun m : Fin 21 =>
        (List.finRange 21).foldl (fun a n => a+entry k m n) 0) := by
    unfold distanceMonomials
    rw [getElem!_pos _ _ (by simpa only [Array.size_ofFn] using k.isLt),Array.getElem_ofFn]
    rfl
  rw [hRow,getElem!_pos _ _ (by simpa only [Array.size_ofFn] using m.isLt),Array.getElem_ofFn,
    hf,zero_add,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem distanceCentre_coeff (θ : ℝ) (k : Fin 71) :
    toRealSeq (partialEval θ (regenerated 9)) (k.val:ℤ) = distancePoly k (Real.cos θ) := by
  rw [partialEval_coefficient,selectTime_regenerated _ _ (by simpa using Nat.le_of_lt_succ k.isLt)]
  have hEven (n : ℤ) (hn : n.natAbs ≤ 20) :
      nominal (9:Fin 10) ((k.val:ℤ),-n)=nominal 9 ((k.val:ℤ),n) := by
    have hi : indexed 70 20 ((k.val:ℤ),n) := (indexed_iff_abs _ _ _).mpr
      ⟨by simpa using Nat.le_of_lt_succ k.isLt,hn⟩
    have hh := (coeff_data_symmetry 9 hi).1
    change center 9 (k.val:ℤ) (-n)=center 9 (k.val:ℤ) n at hh
    unfold nominal
    rw [show (9:Fin 10).val=9 from rfl,hh]
  rw [parameterValue_even_cheb_fin θ 20 _ hEven, distancePoly]
  simp only [eval_T_monomials,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [distanceCoeff_sum]
  change _ = (gaussAdd (∑ n : Fin 21, _))/(scaleNat:ℂ)*(Real.cos θ:ℂ)^m.val
  rw [map_sum,Finset.sum_div,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  let c : ℤ := (if n.val=0 then 1 else 2)*(chebMonomials[n.val]!)[m.val]!
  let z : ℤ×ℤ := center 9 k.val n.val
  change _ = gaussianValue (c*z.1,c*z.2)/(scaleNat:ℂ)*(Real.cos θ:ℂ)^m.val
  rw [gaussianValue_scale c z]
  unfold nominal
  dsimp only [c,z,gaussianValue]
  simp only [show (9:Fin 10).val=9 from rfl]
  split_ifs <;> push_cast <;> ring

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
