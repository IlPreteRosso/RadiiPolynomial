import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadNumeric

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.PackedPolySound

/-! Real and imaginary parts of a Gaussian-integer polynomial use the
same signed coefficient decoding as the scalar arithmetic checker. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Packed Polynomial Finset RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open scoped Polynomial

structure GPoly where
  re : ℤ[X]
  im : ℤ[X]

def GPoly.ofList (x : List GI) : GPoly :=
  ⟨listPoly (x.map Zsqrtd.re),listPoly (x.map Zsqrtd.im)⟩

def GPoly.eval (x : GPoly) (b : ℤ) : GI := ⟨x.re.eval b,x.im.eval b⟩
def GPoly.coeff (x : GPoly) (n : ℕ) : GI := ⟨x.re.coeff n,x.im.coeff n⟩

instance : Add GPoly := ⟨fun a b=>⟨a.re+b.re,a.im+b.im⟩⟩
instance : Mul GPoly := ⟨fun a b=>⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩⟩

theorem GPoly.eval_mul (a b : GPoly) (x : ℤ) : (a*b).eval x=a.eval x*b.eval x := by
  change (⟨(a.re*b.re-a.im*b.im).eval x,(a.re*b.im+a.im*b.re).eval x⟩:GI)=_
  ext <;> simp [GPoly.eval,sub_eq_add_neg]

theorem GPoly.eval_add (a b : GPoly) (x : ℤ) : (a+b).eval x=a.eval x+b.eval x := by
  change (⟨(a.re+b.re).eval x,(a.im+b.im).eval x⟩:GI)=_
  ext <;> simp [GPoly.eval]

theorem GPoly.coeff_add (a b : GPoly) (n : ℕ) : (a+b).coeff n=a.coeff n+b.coeff n := by
  change (⟨(a.re+b.re).coeff n,(a.im+b.im).coeff n⟩:GI)=_
  ext <;> simp [GPoly.coeff]

private def reAdd : GI→+ℤ where
  toFun z := z.re
  map_zero' := rfl
  map_add' _ _ := rfl

private def imAdd : GI→+ℤ where
  toFun z := z.im
  map_zero' := rfl
  map_add' _ _ := rfl

theorem GPoly.coeff_mul_rows (a b : GPoly) (n : ℕ) :
    (a*b).coeff n=∑ q ∈ antidiagonal n, a.coeff q.1*b.coeff q.2 := by
  change (⟨(a.re*b.re-a.im*b.im).coeff n,(a.re*b.im+a.im*b.re).coeff n⟩:GI)=_
  ext
  · change (a.re*b.re-a.im*b.im).coeff n=reAdd (∑ q∈antidiagonal n, a.coeff q.1*b.coeff q.2)
    rw [map_sum,Polynomial.coeff_sub,Polynomial.coeff_mul,Polynomial.coeff_mul,←sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    change _ = (a.coeff q.1*b.coeff q.2).re
    simp [GPoly.coeff,Zsqrtd.re_mul,sub_eq_add_neg]
  · change (a.re*b.im+a.im*b.re).coeff n=imAdd (∑ q∈antidiagonal n, a.coeff q.1*b.coeff q.2)
    rw [map_sum,Polynomial.coeff_add,Polynomial.coeff_mul,Polynomial.coeff_mul,←sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    change _ = (a.coeff q.1*b.coeff q.2).im
    simp [GPoly.coeff,Zsqrtd.im_mul,mul_comm]

theorem GPoly.coeff_ofList (l : List GI) (n : ℕ) :
    (GPoly.ofList l).coeff n=l[n]?.getD 0 := by
  simp only [GPoly.coeff,GPoly.ofList,coeff_listPoly,List.getElem?_map]
  cases l[n]? <;> rfl

theorem GPoly.eval_ofList (l : List GI) : (GPoly.ofList l).eval radix=packedTerm l := by
  induction l with
  | nil => ext <;> simp [GPoly.ofList,GPoly.eval,listPoly,packedTerm]
  | cons a l ih =>
    change (⟨(Polynomial.C a.re+Polynomial.X*(GPoly.ofList l).re).eval radix,
      (Polynomial.C a.im+Polynomial.X*(GPoly.ofList l).im).eval radix⟩:GI)=
        a+(⟨radix,0⟩:GI)*packedTerm l
    rw [←ih]
    ext <;> simp [GPoly.eval,eval_X]

def safe (a : GPoly) : Prop :=
  ∀ n, -(radix/2)≤(a.coeff n).re ∧ (a.coeff n).re<radix-radix/2 ∧
    -(radix/2)≤(a.coeff n).im ∧ (a.coeff n).im<radix-radix/2

theorem GPoly.decode {a : GPoly} (ha : safe a) (m n : ℕ) (hn : n<m) :
    (⟨((digits radix (a.eval radix).re m).toArray)[n]!,
      ((digits radix (a.eval radix).im m).toArray)[n]!⟩:GI)=a.coeff n := by
  have hB : 0<radix := by norm_num [radix,workBits]
  have hr := digits_of_eval radix hB a.re (fun k=>⟨(ha k).1,(ha k).2.1⟩) m n hn
  have hi := digits_of_eval radix hB a.im (fun k=>⟨(ha k).2.2.1,(ha k).2.2.2⟩) m n hn
  ext
  · simp only [getElem!_def,List.getElem?_toArray,GPoly.eval,GPoly.coeff,hr]
  · simp only [getElem!_def,List.getElem?_toArray,GPoly.eval,GPoly.coeff,hi]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
