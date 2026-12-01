import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadRowsExact

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadReturn

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleField

/-! Exact finite Jacobi matrix and signed inverse defect in the
sampled-order coefficient space. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Packed RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.MatrixSoundness
open Matrix Finset

private def keyEquiv : Key ≃ Fin 3×Width where
  toFun j := (⟨j.val%3,Nat.mod_lt _ (by decide)⟩,⟨j.val/3,by have hj:=j.isLt;omega⟩)
  invFun p := ⟨key p.1.val p.2.val,by have h:=p.1.isLt;have hj:=p.2.isLt;unfold key;omega⟩
  left_inv j := by
    apply Fin.ext
    change 3*(j.val/3)+j.val%3=j.val
    omega
  right_inv p := by
    rcases p with ⟨i,k⟩
    have hi:=i.isLt
    apply Prod.ext
    · apply Fin.ext
      change (3*k.val+i.val)%3=i.val
      omega
    · apply Fin.ext
      change (3*k.val+i.val)/3=k.val
      omega

def A_numerators (a : Array (Array GI)) : Matrix Key Key GI :=
  fun i j=>entryAt a i.val j.val

def nominalKernel (o : Label) (p j : Key) : GI :=
  opNumerator (center o) (p.val%3) (j.val%3) (mode p.val-mode j.val)

def nominalDiagonal (o : Label) (n : ℕ) (j : Key) : GI :=
  ⟨3*(n:ℤ)*exponent (center o), 3*mode j.val*frequency (center o)⟩

def nominalNumerators (o : Label) (n : ℕ) : Matrix Key Key GI :=
  fun p j=>nominalKernel o p j+(if p=j then nominalDiagonal o n j else 0)

theorem numerical_product (o : Label) (a : Array (Array GI)) (i j : Key)
    (hSafe : ∀ (i : Key) (j : Fin 3), safe (GProduct a (center o) i.val j.val)) :
    productAt (productArray a (center o)) i.val j.val =
      ∑ p : Key, entryAt a i.val p.val*nominalKernel o p j := by
  rw [packed_head_exact _ _ hSafe]
  let k : Width := ⟨j.val/3,by have h:=j.isLt;omega⟩
  let c : Fin 3 := ⟨j.val%3,Nat.mod_lt _ (by decide)⟩
  have h (s : Fin 3) := coeff_kernel_product a (center o) i.val c.val s.val k
    (fun p hp=>opNumerator_far o s c _ hp)
  change (GProduct a (center o) i.val c.val).coeff (k.val+100) = _
  rw [show (∑ p : Key, entryAt a i.val p.val*nominalKernel o p j) =
      ∑ q : Fin 3×Width, entryAt a i.val (key q.1.val q.2.val)*nominalKernel o (keyEquiv.symm q) j from
        (Fintype.sum_equiv keyEquiv _ _ (by
          intro p
          have h := congrArg Fin.val (keyEquiv.symm_apply_apply p)
          change key (keyEquiv p).1.val (keyEquiv p).2.val=p.val at h
          rw [keyEquiv.symm_apply_apply,h]))]
  rw [Fintype.sum_prod_type,Fin.sum_univ_three]
  simp only [GProduct,GPoly.coeff_add]
  have he (s : Fin 3) (p : Width) :
    nominalKernel o (keyEquiv.symm (s,p)) j =
      opNumerator (center o) s.val c.val ((p.val:ℤ)-(k.val:ℤ)) := by
    have hs := s.isLt
    unfold nominalKernel
    have hA : (keyEquiv.symm (s,p)).val%3=s.val := by
      change (key s.val p.val)%3=s.val
      unfold key
      omega
    have hB : mode (keyEquiv.symm (s,p)).val-mode j.val=(p.val:ℤ)-(k.val:ℤ) := by
      have hp : (key s.val p.val)/3=p.val := by unfold key;omega
      change (((key s.val p.val/3:ℕ):ℤ)-100)-(((j.val/3:ℕ):ℤ)-100)=_
      rw [hp]
      change (p.val:ℤ)-100-(((j.val/3:ℕ):ℤ)-100)=(p.val:ℤ)-((j.val/3:ℕ):ℤ)
      ring
    rw [hA,hB]
  simp_rw [he]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Fin.val_zero,Fin.val_one,show ((2:Fin 3).val)=2 from rfl] at h0 h1 h2 ⊢
  rw [h0,h1,h2]

theorem signed_integer_defect (o : Label) (n : ℕ) (a : Array (Array GI)) (i j : Key)
    (hSafe : ∀ (i : Key) (j : Fin 3), safe (GProduct a (center o) i.val j.val)) :
    exactDefect (productArray a (center o)) a (center o) n i j =
      -numeratorDefect qDen (3*scale) (A_numerators a) (nominalNumerators o n) i j := by
  rw [exactDefect,numerical_product o a i j hSafe]
  simp only [numeratorDefect,Matrix.mul_apply,A_numerators,nominalNumerators,mul_add,sum_add_distrib,
    mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  have he (z : ℕ) : (⟨z,0⟩:GI)=(z:GI) := by
    ext <;> simp
  by_cases h : i=j <;>
    simp [h,nominalDiagonal]; ring_nf; ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
