import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DistanceGridNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupIntegerAction

/-! Exact evaluation of the regenerated distance polynomials at the
rational parameter nodes. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

def distancePoly (k : Fin 71) (s : ℝ) : ℂ :=
  ∑ m : Fin 21,
    gaussianValue ((distanceMonomials[k.val]!)[m.val]!) / (scaleNat:ℂ) * (s:ℂ)^m.val

def gaussAdd : (ℤ×ℤ) →+ ℂ where
  toFun := gaussianValue
  map_zero' := by simp [gaussianValue,gauss]
  map_add' a b := gaussianValue_add a b

private def nodePolyTerm (a : Array (Array (ℤ×ℤ))) (j : ℤ) (k : Fin 71) (m : Fin 21) : ℤ×ℤ :=
  let p := (a[k.val]!)[m.val]!
  let c := j^m.val*8^(20-m.val)
  (p.1*c,p.2*c)

private theorem fold_additive {A R : Type*} [AddMonoid R] (l : List A) (f : A→R) (b : R) :
    l.foldl (fun z a => z+f a) b=b+(l.map f).sum := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih => simp [ih,add_assoc]

theorem distanceGridValue_sum (a : Array (Array (ℤ×ℤ))) (j : ℤ) (k : Fin 71) :
    distanceGridValue a j k=∑ m : Fin 21, nodePolyTerm a j k m := by
  change (List.finRange 21).foldl (fun z m => z+nodePolyTerm a j k m) 0=_
  rw [fold_additive,zero_add,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem distancePoly_node (j : ℤ) (k : Fin 71) :
    distancePoly k ((j:ℝ)/8)=
      gaussianValue (distanceGridValue distanceMonomials j k)/((scaleNat:ℂ)*8^20) := by
  unfold distancePoly
  rw [distanceGridValue_sum]
  change _ = gaussAdd (∑ m : Fin 21, nodePolyTerm distanceMonomials j k m)/_
  rw [map_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  let p := (distanceMonomials[k.val]!)[m.val]!
  let c : ℤ := j^m.val*8^(20-m.val)
  have hc : gaussianValue (nodePolyTerm distanceMonomials j k m)=(c:ℂ)*gaussianValue p := by
    simpa only [nodePolyTerm,c,p,mul_comm] using gaussianValue_scale c p
  change gaussianValue p/(scaleNat:ℂ)*(((j:ℝ)/8:ℝ):ℂ)^m.val =
    gaussianValue (nodePolyTerm distanceMonomials j k m)/_
  rw [hc]
  have hd : (scaleNat:ℂ)≠0 := by norm_num [scaleNat]
  have hPow : (8:ℂ)^m.val*8^(20-m.val)=8^20 := by
    rw [←pow_add, Nat.add_sub_of_le (by omega)]
  dsimp only [c]
  push_cast
  rw [div_pow,←hPow]
  field_simp [hd]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
