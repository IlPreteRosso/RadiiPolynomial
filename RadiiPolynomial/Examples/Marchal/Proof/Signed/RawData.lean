import RadiiPolynomial.Examples.Marchal.Proof.Signed.Raw0
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Raw1
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Raw2
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Raw3
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Raw4
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Raw5
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Raw6
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Raw7
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Raw8
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Raw9

namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

open RadiiPolynomial.PackedPolynomial
open RadiiPolynomial.Examples.Marchal.Internal.PackedGamma
open Polynomial

def rawTable (j : Fin 10) : Array (ℤ×ℤ) :=
  match j.val with
  | 0 => rawTable0
  | 1 => rawTable1
  | 2 => rawTable2
  | 3 => rawTable3
  | 4 => rawTable4
  | 5 => rawTable5
  | 6 => rawTable6
  | 7 => rawTable7
  | 8 => rawTable8
  | _ => rawTable9

theorem rawCheck (j : Fin 10) : rowCheck j (rawTable j) := by
  fin_cases j
  · exact rawCheck0
  · exact rawCheck1
  · exact rawCheck2
  · exact rawCheck3
  · exact rawCheck4
  · exact rawCheck5
  · exact rawCheck6
  · exact rawCheck7
  · exact rawCheck8
  · exact rawCheck9

def allRaw : Array (Array (ℤ × ℤ)) :=
  Array.ofFn rawTable

def rawDimensions : Array (ℕ × ℕ) :=
  Array.ofFn fun j : Fin 10 =>
    let r := raw j
    (r.k,r.n)

theorem rawDimensions_at (j : Fin 10) :
    rawDimensions[j.val]! = ((raw j).k,(raw j).n) := by
  simp [rawDimensions,j.isLt]

def rawCoeff (j : Fin 10) (k n : ℤ) : ℤ × ℤ :=
  let (K,N) := rawDimensions[j.val]!
  if k.natAbs ≤ K ∧ n.natAbs ≤ N then
    (allRaw[j.val]!)[address (k+K).toNat (n+N).toNat]!
  else (0,0)

-- A separate common denominator avoids rational division in the finite check.
end RadiiPolynomial.Examples.Marchal.Internal.Residual
