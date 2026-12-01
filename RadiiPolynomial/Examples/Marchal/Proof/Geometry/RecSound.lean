import RadiiPolynomial.Examples.Marchal.Proof.Geometry.ShapeNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Geometry.DividedReadback
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open RadiiPolynomial.Examples.Marchal.Internal.Residual Polynomial Polynomial.Chebyshev
noncomputable section
set_option maxRecDepth 4096

theorem uPair_sound (x:ℤ) (n:ℕ) :
    ((uPair x n).previous:ℝ)=(U ℝ ((n:ℤ)-1)).eval (x:ℝ) ∧
    ((uPair x n).value:ℝ)=(U ℝ (n:ℤ)).eval (x:ℝ) ∧
    ((uPair x n).previousSlope:ℝ)=(U ℝ ((n:ℤ)-1)).derivative.eval (x:ℝ) ∧
    ((uPair x n).slope:ℝ)=(U ℝ (n:ℤ)).derivative.eval (x:ℝ) := by
  induction n with
  | zero => norm_num [uPair]
  | succ n ih =>
    rcases ih with ⟨hp,hv,hpd,hvd⟩
    simp only [uPair,Nat.cast_succ,add_sub_cancel_right,Int.cast_sub,Int.cast_add,
      Int.cast_mul,Int.cast_ofNat,hp,hv,hpd,hvd,U_add_one ℝ (n:ℤ),
      derivative_sub,derivative_mul,derivative_X,derivative_ofNat,eval_sub,eval_mul,
      eval_X,eval_add,eval_ofNat,zero_mul,zero_add,mul_one]
    simp

theorem tPair_sound (x:ℤ) (n:ℕ) :
    ((tPair x n).1:ℝ)=(T ℝ ((n:ℤ)-1)).eval (x:ℝ) ∧
    ((tPair x n).2:ℝ)=(T ℝ (n:ℤ)).eval (x:ℝ) := by
  induction n with
  | zero => simp [tPair]
  | succ n ih =>
    simp only [tPair,Nat.cast_succ,add_sub_cancel_right,Int.cast_sub,Int.cast_mul,
      Int.cast_ofNat,ih.1,ih.2,T_add_one ℝ (n:ℤ),eval_sub,eval_mul,eval_ofNat,eval_X,and_self]

end
end RadiiPolynomial.Examples.Marchal.Internal.Geometry
