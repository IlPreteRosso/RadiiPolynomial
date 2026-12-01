import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CompactDigits
import RadiiPolynomial.Examples.Marchal.Proof.Signed.RawFormula

/-! Signed polynomial matrix multiplication in compact integers. Retain
the standard expression width and room along the same arithmetic path. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open Polynomial
open RadiiPolynomial.PackedPolynomial RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.PackedGamma
open scoped Polynomial BigOperators

structure PackedTerm where
  digits : ℤ
  degree : ℕ
  room : ℤ
  deriving Inhabited

def PackedTerm.ofExpr (p : Expr) : PackedTerm :=
  ⟨p.packed digitBits, p.degreeBound, p.sizeBound⟩

def PackedTerm.add (a b : PackedTerm) : PackedTerm :=
  ⟨a.digits+b.digits,max a.degree b.degree,a.room+b.room⟩

def PackedTerm.mul (a b : PackedTerm) : PackedTerm :=
  ⟨a.digits*b.digits,a.degree+b.degree,((a.degree+b.degree+1:ℕ):ℤ)*a.room*b.room⟩

def PackedTerm.const (a : ℤ) : PackedTerm := ⟨a,0,|a|⟩

structure PackedComplex where
  re : PackedTerm
  im : PackedTerm
  deriving Inhabited

def PackedComplex.ofExpr (p : CExpr) : PackedComplex :=
  ⟨PackedTerm.ofExpr p.re,PackedTerm.ofExpr p.im⟩

def PackedComplex.add (a b : PackedComplex) : PackedComplex :=
  ⟨a.re.add b.re,a.im.add b.im⟩

def PackedComplex.mul (a b : PackedComplex) : PackedComplex :=
  ⟨(a.re.mul b.re).add ((PackedTerm.const (-1)).mul (a.im.mul b.im)),
   (a.re.mul b.im).add (a.im.mul b.re)⟩

@[simp] theorem complex_of_add (a b : CExpr) :
    PackedComplex.ofExpr (a.add b) =
      (PackedComplex.ofExpr a).add (PackedComplex.ofExpr b) := rfl

@[simp] theorem complex_of_mul (a b : CExpr) :
    PackedComplex.ofExpr (a.mul b) =
      (PackedComplex.ofExpr a).mul (PackedComplex.ofExpr b) := rfl

def dotExpr {m : ℕ} (a b : Fin m → CExpr) (c : CExpr) : CExpr :=
  (List.finRange m).foldl (fun total j => total.add ((a j).mul (b j))) c

def packedDot {m : ℕ} (a b : Fin m → PackedComplex) (c : PackedComplex) : PackedComplex :=
  (List.finRange m).foldl (fun total j => total.add ((a j).mul (b j))) c

theorem packedDot_eq {m : ℕ} (a b : Fin m → CExpr) (c : CExpr) :
    packedDot (fun j => PackedComplex.ofExpr (a j)) (fun j => PackedComplex.ofExpr (b j))
      (PackedComplex.ofExpr c) = PackedComplex.ofExpr (dotExpr a b c) := by
  unfold dotExpr packedDot
  induction List.finRange m generalizing c with
  | nil => rfl
  | cons j js ih =>
    simp only [List.foldl_cons,←complex_of_mul,←complex_of_add]
    exact ih _

def hasRoom (p : PackedComplex) : Prop := 2*p.re.room < base ∧ 2*p.im.room < base

instance (p : PackedComplex) : Decidable (hasRoom p) := by unfold hasRoom; infer_instance

def packedAxis (n : ℕ) (p : PackedComplex) : ℕ :=
  axisNorm n p.re.digits + axisNorm n p.im.digits

theorem packedAxis_eq (n : ℕ) (e : CExpr) (h : hasRoom (PackedComplex.ofExpr e)) :
    packedAxis n (PackedComplex.ofExpr e) =
      ∑ k ∈ Finset.range n, ((e.re.poly.coeff k).natAbs+(e.im.poly.coeff k).natAbs) := by
  change axisNorm n (e.re.packed digitBits)+axisNorm n (e.im.packed digitBits)=_
  rw [axisNorm_packed e.re n h.1,axisNorm_packed e.im n h.2,Finset.sum_add_distrib]

end RadiiPolynomial.Examples.Marchal.Internal.Validation
