import RadiiPolynomial.Examples.Marchal.Proof.Center.RawRealization

/-! Direct synthesis of the entire checked raw rectangle from its signed
finite coefficients in the weighted Banach algebra. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg

noncomputable section

def rawValue (j : Fin 10) (p : ℤ×ℤ) : ℂ :=
  (commonDenom:ℂ)⁻¹*gauss (rawCoeff j p.1 p.2).1 (rawCoeff j p.1 p.2).2

theorem rawApprox_synthesis (j : Fin 10) :
    rawApprox j =
      ∑ n ∈ Finset.range (2*(raw j).n+1), ∑ k ∈ Finset.range (2*(raw j).k+1),
      (single (signedIndex (raw j).k (raw j).n k n)
        (rawValue j (signedIndex (raw j).k (raw j).n k n)) : Family) := by
  let a := (rawM j).data
  let b := numeratorMeaning a
  have hD : commonDenom ≠ 0 := by unfold commonDenom scaleNat; positivity
  have hb : realize b = realize a :=
    normalized_align (k := (raw j).k) (n := (raw j).n) (den := commonDenom) a
      le_rfl le_rfl (raw_sizes j).2.2 hD (rawM j).den_ne
  change realize a = _
  rw [← hb,realize_sum]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro k hk
  let p := signedIndex (raw j).k (raw j).n k n
  have hk' := Finset.mem_range.mp hk
  have hn' := Finset.mem_range.mp hn
  change k < 2*(raw j).k+1 at hk'
  change n < 2*(raw j).n+1 at hn'
  have h :  indexed (raw j).k (raw j).n p := by
    unfold indexed
    dsimp [p,signedIndex]
    omega
  have hk₀ : (p.1+(raw j).k).toNat = k := by dsimp [p,signedIndex]; omega
  have hn₀ : (p.2+(raw j).n).toNat = n := by dsimp [p,signedIndex]; omega
  have he := realize_coeff b p
  change toRealSeq (realize b) p =
    if indexed (raw j).k (raw j).n p then
      valueCoeff b (p.1+(raw j).k).toNat (p.2+(raw j).n).toNat else 0 at he
  rw [ite_eq_left h,hk₀,hn₀,hb] at he
  change toRealSeq (rawApprox j) p = _ at he
  rw [rawApprox_coeff] at he
  change (single p (valueCoeff b k n) : Family) = single p (rawValue j p)
  rw [← he]
  rfl

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
