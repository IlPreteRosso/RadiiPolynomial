import RadiiPolynomial.Examples.Marchal.Proof.Geometry.PolynomialValues
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open Polynomial Polynomial.Chebyshev

theorem cast_area {a b c d e:ℤ} (A B C D E : ℝ)
    (ha:(a:ℝ)=A) (hb:(b:ℝ)=B) (hc:(c:ℝ)=C) (hd:(d:ℝ)=D) (he:(e:ℝ)=E)
    (h:a*b-c*d=e) : A*B-C*D=E := by
  rw [←ha,←hb,←hc,←hd,←he]
  exact_mod_cast h

theorem witness_eval (w:Fin 139→ℤ) (k:ℤ) :
    ((∑ j:Fin 139,w j*(tPair k j.val).2:ℤ):ℝ)=(witnessFrom w).eval (k:ℝ) := by
  simp only [witnessFrom,Int.cast_sum,Int.cast_mul,eval_finsetSum,eval_mul,eval_C]
  apply Finset.sum_congr rfl;intro j _
  exact congrArg (fun r:ℝ => (w j:ℝ)*r) (tPair_sound k j.val).2

end RadiiPolynomial.Examples.Marchal.Internal.Geometry
