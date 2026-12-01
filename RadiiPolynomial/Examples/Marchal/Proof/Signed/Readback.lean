import RadiiPolynomial.Examples.Marchal.Proof.Signed.HeadFormula

/-! The verified packed expressions expose their actual coefficient rows. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

open RadiiPolynomial.PackedPolynomial
open RadiiPolynomial.Examples.Marchal.Internal.PackedGamma
open Polynomial

theorem expressionTable_coeff_at {a : Array ℤ} {i : ℕ} (h : i < a.size) :
    (expressionTable a).poly.coeff i = a[i] := by
  have hpow : i < 2^(a.size.log2+1) := h.trans Nat.lt_log2_self
  simp [expressionTable, table_coeff, hpow, h]

theorem witnessExpr_coeff_at {a : Array (ℤ×ℤ)} {n : ℕ} (h : n < a.size) :
    ((witnessExpr a).re.poly.coeff n, (witnessExpr a).im.poly.coeff n) = a[n] := by
  have hr : n < (a.map Prod.fst).size := by simpa using h
  have hi : n < (a.map Prod.snd).size := by simpa using h
  simp only [witnessExpr]
  rw [expressionTable_coeff_at hr, expressionTable_coeff_at hi]
  simp

theorem rawWitnessSizes (j : Fin 10) :
    (allRaw[j.val]!).size = address (2*(raw j).k) (2*(raw j).n) + 1 := by
  revert j
  native_decide

theorem rawCoefficient (j : Fin 10) (k n : ℤ)
    (hk : k.natAbs ≤ (raw j).k) (hn : n.natAbs ≤ (raw j).n) :
    let p := address (k+(raw j).k).toNat (n+(raw j).n).toNat
    ((rawNumerator j).re.poly.coeff p, (rawNumerator j).im.poly.coeff p) = rawCoeff j k n := by
  let p := address (k+(raw j).k).toNat (n+(raw j).n).toNat
  have h₁ : (k+(raw j).k).toNat ≤ 2*(raw j).k := by omega
  have h₂ : (n+(raw j).n).toNat ≤ 2*(raw j).n := by omega
  have h : p < (allRaw[j.val]!).size := by
    rw [rawWitnessSizes]
    change W*(n+(raw j).n).toNat+(k+(raw j).k).toNat <
      W*(2*(raw j).n)+2*(raw j).k+1
    exact Nat.lt_succ_of_le (Nat.add_le_add (Nat.mul_le_mul_left _ h₂) h₁)
  have H : allRaw[j.val]! = rawTable j := by
    simp [allRaw,j.isLt]
  rcases rowCheck_sound (rawCheck j) with ⟨hre,him⟩
  rw [← H] at hre him
  change ((rawNumerator j).re.poly.coeff p, (rawNumerator j).im.poly.coeff p) = rawCoeff j k n
  rw [hre,him,witnessExpr_coeff_at h]
  simp [rawCoeff,rawDimensions_at,hk,hn,p,h]

theorem headSymmetryAt (i : Fin activeRows) (n : Fin 241) :
    let (j,k) := layout[i.val]!
    if 3 ≤ j.val ∧ j.val ≤ 8 then
      let (re,im) := rawCoeff j k ((n.val:ℤ)-120)
      rawCoeff j (-k) ((n.val:ℤ)-120) =
        (if j = 4 ∨ j = 6 ∨ j = 8 then (-re,-im) else (re,im))
    else True := by
  revert i n
  native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Residual
