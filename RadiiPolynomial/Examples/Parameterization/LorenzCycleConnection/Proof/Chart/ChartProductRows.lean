import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartPackedSafety

/-! Recovering the exact Taylor and signed Fourier antidiagonal
from one encoded product exponent. -/
noncomputable section
set_option maxRecDepth 4096
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle Finset

private def candidatePairs (n : ℕ) (k : ℤ) : Finset (ℕ×ℤ) :=
  Icc (n-22) (min n 22) ×ˢ Icc (max (-100) (k-100)) (min 100 (k+100))

theorem direct_eq_chartPoly (a : Array GI) (j n : ℕ) (k : Fin 401) :
    (chartPoly a 0*chartPoly a j).coeff (n*401+k.val)=
      directChartProduct a j n ((k.val:ℤ)-200) := by
  let K := (k.val:ℤ)-200
  let S : Finset (ℕ×ℕ) := antidiagonal (n*401+k.val)
  let T := candidatePairs n K
  let p (q : ℕ×ℕ) := (chartPoly a 0).coeff q.1*(chartPoly a j).coeff q.2
  let r (q : ℕ×ℤ) := approx a q.1 0 q.2*approx a (n-q.1) j (K-q.2)
  let f (q : ℕ×ℕ) := (q.1/401,(((q.1%401):ℕ):ℤ)-100)
  have hk := k.isLt
  have hf (q : ℕ×ℕ) (hs : q∈S) (hd : p q≠0) :
      f q∈T ∧ p q=r (f q) := by
    have hb₁ : q.1/401<23 ∧ q.1%401<201 := by
      by_contra h
      exact hd (by simp [p,coeff_chartPoly,h])
    have hb₂ : q.2/401<23 ∧ q.2%401<201 := by
      by_contra h
      exact hd (by simp [p,coeff_chartPoly,h])
    have he : q.1+q.2=n*401+k.val := mem_antidiagonal.mp hs
    have ht : q.1/401+q.2/401=n := by omega
    have hm : q.1%401+q.2%401=k.val := by omega
    have ht' : q.2/401=n-q.1/401 := by omega
    have hm' : (((q.2%401):ℕ):ℤ)-100=K-((((q.1%401):ℕ):ℤ)-100) := by dsimp [K];omega
    constructor
    · dsimp [f,T,candidatePairs]
      simp only [mem_product,mem_Icc,le_min_iff,max_le_iff]
      omega
    · simp only [p,coeff_chartPoly,ite_eq_left hb₁,ite_eq_left hb₂,r,f]
      rw [ht',hm']
  rw [GPoly.coeff_mul_rows]
  change (∑ q∈S,p q)=_
  have hr : directChartProduct a j n K=∑ q∈T,r q := by
    unfold directChartProduct T candidatePairs
    rw [Finset.sum_product]
  rw [hr]
  refine sum_bij_ne_zero (fun q _ _=>f q) (fun q h hn=>(hf q h hn).1) ?_ ?_
    (fun q h hn=>(hf q h hn).2)
  · intro q₁ hq₁ hd₁ q₂ hq₂ hd₂ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    have h3 : q₁.1+q₁.2=n*401+k.val := mem_antidiagonal.mp hq₁
    have h4 : q₂.1+q₂.2=n*401+k.val := mem_antidiagonal.mp hq₂
    apply Prod.ext
    · dsimp [f] at h1 h2
      omega
    · dsimp [f] at h1 h2
      omega
  · intro q hq hd
    rcases q with ⟨t,m⟩
    have hr : n-22≤t ∧ t≤min n 22 ∧ max (-100) (K-100)≤m ∧ m≤min 100 (K+100) := by
      simp only [T,candidatePairs,mem_product,mem_Icc] at hq
      exact ⟨hq.1.1,hq.1.2,hq.2.1,hq.2.2⟩
    have hA : 0≤m+100 ∧ m+100≤200 := by omega
    have hB : 0≤K-m+100 ∧ K-m+100≤200 := by omega
    let u := t*401+(m+100).toNat
    let v := (n-t)*401+(K-m+100).toNat
    have hU : u/401=t ∧ u%401=(m+100).toNat := by dsimp [u];omega
    have hV : v/401=n-t ∧ v%401=(K-m+100).toNat := by dsimp [v];omega
    have hu : u/401<23 ∧ u%401<201 := by omega
    have hv : v/401<23 ∧ v%401<201 := by omega
    have hab : u+v=n*401+k.val := by dsimp [u,v,K] at *;omega
    have hu' : (((u%401):ℕ):ℤ)-100=m := by rw [hU.2];omega
    have hv' : (((v%401):ℕ):ℤ)-100=K-m := by rw [hV.2];omega
    have ht : t<23 ∧ u%401<201 := ⟨by omega,hu.2⟩
    have ht' : n-t<23 ∧ v%401<201 := ⟨by omega,hv.2⟩
    have he : p (u,v)=r (t,m) := by
      simp only [p,r,coeff_chartPoly,hU.1,hV.1,hu',hv',ite_eq_left ht,ite_eq_left ht']
    have hfr : f (u,v)=(t,m) := Prod.ext hU.1 hu'
    exact ⟨(u,v),mem_antidiagonal.mpr hab,he ▸ hd,hfr⟩

theorem packed_projection_exact (o : Label) (j : Fin 3) (n : ℕ) (k : Fin 401) (hn : n<45) :
    (productValues (chartData o) j.val)[n*401+k.val]! =
      directChartProduct (chartData o) j.val n ((k.val:ℤ)-200) := by
  let p : Fin (45*401) := ⟨n*401+k.val,by have := k.isLt;omega⟩
  exact (chartPacked_is_product o j p).trans (direct_eq_chartPoly _ _ _ _)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
