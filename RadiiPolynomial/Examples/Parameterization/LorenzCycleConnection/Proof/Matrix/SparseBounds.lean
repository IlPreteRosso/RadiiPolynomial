import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Matrix.GaussianChecker

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Matrix.SparseDecode

import Mathlib.Data.Nat.Sqrt

open scoped BigOperators
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.MatrixSoundness

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix

def cap (e : Entry) : Nat := Nat.sqrt (e.re.natAbs^2+e.im.natAbs^2)+1
def gaussian (e : Entry) : GaussianInt := ⟨e.re,e.im⟩

theorem cap_sound (e : Entry) : (gaussian e).norm ≤ (cap e : ℤ)^2 := by
  have h := (Nat.lt_succ_sqrt' (e.re.natAbs^2+e.im.natAbs^2)).le
  have hh : ((e.re.natAbs^2+e.im.natAbs^2 : Nat) : ℤ) ≤ ((cap e : Nat) : ℤ)^2 := by
    exact_mod_cast h
  have hn : (gaussian e).norm = e.re^2+e.im^2 := by
    simp [gaussian, Zsqrtd.norm]
    ring
  rw [hn]
  simpa only [Nat.cast_add, Nat.cast_pow, Int.natCast_natAbs, sq_abs] using hh

def atColumn (cols : Array (List Entry)) (j : Nat) : List Entry := cols[j]!

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
