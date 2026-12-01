import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.GaussianPacking

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.CenterBounds

/-! The packed sampled matrices multiply the signed finite
linearization. The rear polynomial exponent is reversed to
recover the spatial column difference. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Packed Polynomial Finset
open scoped Polynomial

def rowTerms (a : Array (Array GI)) (i j : ℕ) :=
  (List.range 201).map fun p => entryAt a i (key j p)

def kernelTerms (v : Array GI) (i j : ℕ) :=
  (List.range 201).map fun p => opNumerator v i j (100-(p:ℤ))

private theorem coerced_map (v : List ℕ) (f : ℤ→GI) :
    ((do let p ← v; pure (p:ℤ)).map f) = v.map (fun (p:ℕ)=>f (p:ℤ)) := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    change f (p:ℤ) :: ((do let p ← v; pure (p:ℤ)).map f) = _
    rw [ih,List.map_cons]

private theorem kernelTerms_nat (a : Array GI) (i j : ℕ) :
    kernelTerms a i j=(List.range 201).map (fun (m : ℕ)=>opNumerator a i j (100-(m:ℤ))) := by
  unfold kernelTerms
  apply coerced_map

def GProduct (a : Array (Array GI)) (v : Array GI) (i j : ℕ) : GPoly :=
  GPoly.ofList (rowTerms a i 0) * GPoly.ofList (kernelTerms v 0 j) +
  GPoly.ofList (rowTerms a i 1) * GPoly.ofList (kernelTerms v 1 j) +
  GPoly.ofList (rowTerms a i 2) * GPoly.ofList (kernelTerms v 2 j)

private theorem eval_GProduct (a : Array (Array GI)) (v : Array GI) (i j : ℕ) :
    (GProduct a v i j).eval radix =
      packedMatrixRow a i 0 * packedKernel v 0 j +
      packedMatrixRow a i 1 * packedKernel v 1 j +
      packedMatrixRow a i 2 * packedKernel v 2 j := by
  simp only [GProduct,GPoly.eval_add,GPoly.eval_mul,GPoly.eval_ofList]
  rfl

private theorem product_raster_bound (a b : List GI)
    (ha : a.length≤201) (hb : b.length≤201)
    (haC : ∀ z∈a, |z.re|≤2^40 ∧ |z.im|≤2^40)
    (hbC : ∀ z∈b, |z.re|≤2^90 ∧ |z.im|≤2^90) (n : ℕ) :
    |((GPoly.ofList a*GPoly.ofList b).coeff n).re|≤2^141 ∧
    |((GPoly.ofList a*GPoly.ofList b).coeff n).im|≤2^141 := by
  have hR (l m : List ℤ) (hl : l.length≤201) (hm : m.length≤201)
      (hlC : ∀ x∈l, |x|≤2^40) (hmC : ∀ x∈m, |x|≤2^90) :
      |(listPoly l*listPoly m).coeff n|≤2^140 :=
    (coeff_prod_bound hl hm (by positivity) (by positivity) hlC hmC n).trans (by norm_num)
  have h (f g : GI→ℤ) (hf : ∀ z∈a,|f z|≤2^40) (hg : ∀ z∈b,|g z|≤2^90) :=
    hR (a.map f) (b.map g) (by simpa) (by simpa)
      (fun x hx=>by obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx;exact hf y hy)
      (fun x hx=>by obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx;exact hg y hy)
  constructor
  · change |(listPoly (a.map Zsqrtd.re)*listPoly (b.map Zsqrtd.re)-
      listPoly (a.map Zsqrtd.im)*listPoly (b.map Zsqrtd.im)).coeff n|≤_
    rw [Polynomial.coeff_sub]
    refine (abs_sub _ _).trans ((add_le_add (h _ _ (fun _ hz=>(haC _ hz).1) (fun _ hz=>(hbC _ hz).1))
      (h _ _ (fun _ hz=>(haC _ hz).2) (fun _ hz=>(hbC _ hz).2))).trans (by norm_num))
  · change |(listPoly (a.map Zsqrtd.re)*listPoly (b.map Zsqrtd.im)+
      listPoly (a.map Zsqrtd.im)*listPoly (b.map Zsqrtd.re)).coeff n|≤_
    rw [Polynomial.coeff_add]
    refine (abs_add_le _ _).trans ((add_le_add (h _ _ (fun _ hz=>(haC _ hz).1) (fun _ hz=>(hbC _ hz).2))
      (h _ _ (fun _ hz=>(haC _ hz).2) (fun _ hz=>(hbC _ hz).1))).trans (by norm_num))

theorem GProduct_safe (a : Array (Array GI)) (v : Array GI)
    (ha : ∀ i j : Key, |(entryAt a i.val j.val).re|≤2^40 ∧ |(entryAt a i.val j.val).im|≤2^40)
    (hb : ∀ i j : Fin 3, ∀ k : Width,
      |(opNumerator v i.val j.val (100-(k.val:ℤ))).re|≤2^90 ∧
      |(opNumerator v i.val j.val (100-(k.val:ℤ))).im|≤2^90)
    (i : Key) (j : Fin 3) :
    safe (GProduct a v i.val j.val) := by
  intro n
  have h (c : Fin 3) :
      |((GPoly.ofList (rowTerms a i.val c.val)*GPoly.ofList (kernelTerms v c.val j.val)).coeff n).re|≤2^141 ∧
      |((GPoly.ofList (rowTerms a i.val c.val)*GPoly.ofList (kernelTerms v c.val j.val)).coeff n).im|≤2^141 := by
    apply product_raster_bound _ _ (by simp only [rowTerms,List.length_map,List.length_range,le_refl])
      (by rw [kernelTerms_nat,List.length_map,List.length_range]) _ _ n
    · intro z hz
      obtain ⟨(p:ℕ),hp,rfl⟩:=List.mem_map.mp hz
      have hp' := List.mem_range.mp hp
      exact ha i ⟨key c.val p,by have hc:=c.isLt;unfold key;omega⟩
    · intro z hz
      rw [kernelTerms_nat] at hz
      obtain ⟨(p:ℕ),hp,rfl⟩:=List.mem_map.mp hz
      exact hb c j ⟨p,List.mem_range.mp hp⟩
  have hRe : |((GProduct a v i.val j.val).coeff n).re|≤2^143 := by
    simp only [GProduct,GPoly.coeff_add]
    apply (abs_add_le _ _).trans
    apply (add_le_add ((abs_add_le _ _).trans (add_le_add (h 0).1 (h 1).1)) (h 2).1).trans
    norm_num
  have hIm : |((GProduct a v i.val j.val).coeff n).im|≤2^143 := by
    simp only [GProduct,GPoly.coeff_add]
    apply (abs_add_le _ _).trans
    apply (add_le_add ((abs_add_le _ _).trans (add_le_add (h 0).2 (h 1).2)) (h 2).2).trans
    norm_num
  have h := abs_le.mp hRe
  have h' := abs_le.mp hIm
  norm_num [radix,workBits] at *
  omega

private theorem arrayGetD {α : Type*} {n : ℕ} (f : Fin n→α)
    (j : ℕ) (h : j<n) (d : α) :
    (Array.ofFn f)[j]?.getD d=f ⟨j,h⟩ := by
  rw [Array.getElem?_eq_getElem (by simpa only [Array.size_ofFn] using h),
    Array.getElem_ofFn,Option.getD_some]

private theorem arrayGetBang {α : Type*} [Inhabited α] {n : ℕ} (f : Fin n→α)
    (j : ℕ) (h : j<n) :
    (Array.ofFn f)[j]! = f ⟨j,h⟩ := RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.listTable_lookup f ⟨j,h⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
/-- The packed checker extracts the coefficient of a genuine Gaussian
integer polynomial. -/
theorem packed_head_exact (a : Array (Array GI)) (v : Array GI)
    (hSafe : ∀ (i : Key) (j : Fin 3), safe (GProduct a v i.val j.val))
    (i j : Key) :
    productAt (productArray a v) i.val j.val =
     (GProduct a v i.val (j.val%3)).coeff (j.val/3+100) := by
  have hj0 := j.isLt
  have hk : j.val/3<201 := by omega
  have hj : j.val%3<3 := Nat.mod_lt _ (by decide)
  let k : Width := ⟨j.val/3,hk⟩
  let m : Fin 3 := ⟨j.val%3,hj⟩
  have h := GPoly.decode (hSafe i m) 401 (k.val+100) (by dsimp [k];omega)
  rw [eval_GProduct] at h
  have h1 : 3+m.val<9 := by omega
  have h2 : 6+m.val<9 := by omega
  have hk1 : (3+m.val)/3=1 := by omega
  have hk2 : (6+m.val)/3=2 := by omega
  have hm1 : (3+m.val)%3=m.val := by omega
  have hm2 : (6+m.val)%3=m.val := by omega
  have hm0 : m.val/3=0 := by omega
  have hmr : m.val%3=m.val := by omega
  rw [show j.val=3*k.val+m.val by dsimp [k,m];omega,
    show (3*k.val+m.val)%3=m.val by omega,show (3*k.val+m.val)/3=k.val by omega]
  unfold productAt productArray
  rw [arrayGetD _ _ i.isLt,show (3*k.val+m.val)%3=m.val by omega,
    arrayGetD _ _ (by exact m.isLt),show (3*k.val+m.val)/3=k.val by omega,
    arrayGetD _ _ (by exact k.isLt)]
  simp only [arrayGetBang,show (0:ℕ)<3 by decide,show (1:ℕ)<3 by decide,show (2:ℕ)<3 by decide,
    show m.val<9 by omega,h1,h2,hm0,hmr,hk1,hk2,hm1,hm2]
  exact h

/-- The coefficient multiplying mode p−100 uses kernel offset
p−q, even though the packed kernel list uses reversed mode order. -/
theorem coeff_kernel_product (a : Array (Array GI)) (v : Array GI)
    (i j c : ℕ) (k : Width)
    (hzero : ∀ p : Width, 100<((p.val:ℤ)-(k.val:ℤ)).natAbs →
      opNumerator v c j ((p.val:ℤ)-(k.val:ℤ))=0) :
    (GPoly.ofList (rowTerms a i c) * GPoly.ofList (kernelTerms v c j)).coeff (k.val+100) =
      ∑ p : Width, entryAt a i (key c p.val)*opNumerator v c j ((p.val:ℤ)-(k.val:ℤ)) := by
  rw [GPoly.coeff_mul_rows,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [GPoly.coeff_ofList]
  let d : ℕ → GI := fun p =>
    (rowTerms a i c)[p]?.getD 0 * (kernelTerms v c j)[k.val+100-p]?.getD 0
  let e : ℕ → GI := fun p => entryAt a i (key c p)*opNumerator v c j ((p:ℤ)-(k.val:ℤ))
  have hd (p : ℕ) (hp : p∈range (k.val+100+1)) (hp' : p∈range 201) : d p=e p := by
    have hp1 := mem_range.mp hp
    have hp2 := mem_range.mp hp'
    unfold d e rowTerms
    rw [kernelTerms_nat]
    rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa only [List.length_range] using hp2),
      List.getElem_range,Option.map_some,Option.getD_some]
    by_cases hz : k.val+100-p<201
    · rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa only [List.length_range] using hz),
        List.getElem_range,Option.map_some,Option.getD_some]
      have hpq : (100:ℤ)-(k.val+100-p:ℕ)=(p:ℤ)-(k.val:ℤ) := by omega
      rw [hpq]
    · rw [List.getElem?_map,List.getElem?_eq_none (by simpa only [List.length_range] using not_lt.mp hz),
        Option.map_none,Option.getD_none,mul_zero]
      rw [hzero ⟨p,hp2⟩ (by change 100<((p:ℤ)-(k.val:ℤ)).natAbs; omega),mul_zero]
  have hd' (p : ℕ) (_ : p∈range (k.val+100+1)) (hp' : p∉range 201) : d p=0 := by
    unfold d rowTerms
    rw [List.getElem?_map,List.getElem?_eq_none (by simpa [List.length_range,mem_range] using hp'),
      Option.map_none,Option.getD_none,zero_mul]
  have he' (p : ℕ) (hp : p∈range 201) (hp' : p∉range (k.val+100+1)) : e p=0 := by
    have hpp := not_lt.mp (fun h => hp' (mem_range.mpr h))
    unfold e
    rw [hzero ⟨p,mem_range.mp hp⟩ (by change 100<((p:ℤ)-(k.val:ℤ)).natAbs; omega),mul_zero]
  change ∑ p∈range (k.val+100+1),d p = ∑ p : Width,e p.val
  rw [Fin.sum_univ_eq_sum_range]
  exact sum_bij_ne_zero (fun p _ _ => p)
    (fun p hp hp0=>by
      by_contra h
      exact hp0 (hd' p hp h))
    (by intros; assumption)
    (fun p hp hp0=>by
      have hx : p∈range (k.val+100+1) := by
        by_contra h
        exact hp0 (he' p hp h)
      exact ⟨p,hx,by rwa [hd p hx hp],rfl⟩)
    (fun p hp hp0=> hd p hp (by by_contra h; exact hp0 (hd' p hp h)))

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
