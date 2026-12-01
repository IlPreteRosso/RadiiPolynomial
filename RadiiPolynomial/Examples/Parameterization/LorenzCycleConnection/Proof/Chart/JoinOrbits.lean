import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HalfTrajectories

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.MatchingTheorem

/-! Joining solutions with the same value at a shared endpoint
preserves the ordinary differential equation at that point. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
open Filter Set
open scoped Topology
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting

abbrev SolvesOn (u : ℝ→Spatial) (s : Set ℝ) : Prop :=
  ∀ t∈s, HasDerivWithinAt u (lorenz (u t)) s t

def joinAt (a : ℝ) (u v : ℝ→Spatial) : ℝ→Spatial :=
  fun t => if t≤a then u t else v t

theorem joinAt_left {a t : ℝ} (u v : ℝ→Spatial) (ht : t≤a) :
    joinAt a u v t=u t := by simp [joinAt,ht]

theorem joinAt_right {a t : ℝ} (u v : ℝ→Spatial) (ht : a≤t) (he : u a=v a) :
    joinAt a u v t=v t := by
  rcases ht.eq_or_lt with rfl | h
  · exact (joinAt_left u v le_rfl).trans he
  · simp [joinAt,h.not_ge]

theorem solves_joinAt {a : ℝ} {u v : ℝ→Spatial} {s t : Set ℝ}
    (hs : s⊆Iic a) (ht : t⊆Ici a) (hu : SolvesOn u s) (hv : SolvesOn v t)
    (hsa : a∈s) (hta : a∈t) (h : u a=v a) :
    SolvesOn (joinAt a u v) (s∪t) := by
  intro r hr
  have hl (x : ℝ) (hx : x∈s) : joinAt a u v x=u x := joinAt_left _ _ (hs hx)
  have hh (x : ℝ) (hx : x∈t) : joinAt a u v x=v x := joinAt_right _ _ (ht hx) h
  by_cases hlt : r<a
  · have hr' : r∈s := hr.elim id fun ht' => False.elim (hlt.not_ge (ht ht'))
    rw [hl r hr']
    have hd := (hu r hr').congr_of_mem hl hr'
    have hh' : s∪t =ᶠ[𝓝 r] s := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      change x<a at hx
      apply propext
      change (x∈s ∨ x∈t) ↔ x∈s
      exact ⟨fun h => h.elim id (fun ht' => False.elim (hx.not_ge (mem_Ici.mp (ht ht')))),
        Or.inl⟩
    exact hd.congr_set hh'.symm
  by_cases hgt : a<r
  · have hr' : r∈t := hr.elim (fun hs' => False.elim (hgt.not_ge (hs hs'))) id
    rw [hh r hr']
    have hd := (hv r hr').congr_of_mem hh hr'
    have hh' : s∪t =ᶠ[𝓝 r] t := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      change a<x at hx
      apply propext
      change (x∈s ∨ x∈t) ↔ x∈t
      exact ⟨fun h => h.elim (fun hs' => False.elim (hx.not_ge (mem_Iic.mp (hs hs')))) id,
        Or.inr⟩
    exact hd.congr_set hh'.symm
  have hr0 : r=a := by linarith
  subst r
  rw [hl a hsa]
  have h1 := (hu a hsa).congr_of_mem hl hsa
  have h2 := (hv a hta).congr_of_mem hh hta
  rw [←h] at h2
  exact h1.union h2

/-- Translate the flow on the time interval by the actual elapsed time. -/
theorem translates_solution {u : ℝ→Spatial} {s : Set ℝ} (hu : SolvesOn u s) (d : ℝ) :
    SolvesOn (fun t => u (t-d)) {t | t-d∈s} := by
  intro t ht
  have h := (hu (t-d) ht).scomp t
    ((hasDerivAt_id t).sub_const d).hasDerivWithinAt (fun _ hx => hx)
  simp only [one_smul] at h
  exact h

/-- Arbitrarily many equal-length closed solution arcs can be joined
using the same local derivative statement at every internal endpoint. -/
theorem join_finite_arcs {N : ℕ} (hN : 0<N) {d : ℝ} (hd : 0<d)
    (γ : Fin N→ℝ→Spatial)
    (hγ : ∀ j, SolvesOn (γ j) (Icc 0 d))
    (hjoin : ∀ j k : Fin N, k.val=j.val+1 → γ j d=γ k 0) :
    ∃ g : ℝ→Spatial, SolvesOn g (Icc 0 ((N:ℝ)*d)) ∧
      g 0=γ ⟨0,hN⟩ 0 ∧ g ((N:ℝ)*d)=γ ⟨N-1,by omega⟩ d := by
  have haux (n : ℕ) (hn : n<N) :
      ∃ g : ℝ→Spatial, SolvesOn g (Icc 0 (((n+1:ℕ):ℝ)*d)) ∧
        g 0=γ ⟨0,hN⟩ 0 ∧ g (((n+1:ℕ):ℝ)*d)=γ ⟨n,hn⟩ d := by
    induction n with
    | zero => exact ⟨γ ⟨0,hN⟩,by simpa using hγ ⟨0,hN⟩,rfl,by simp⟩
    | succ n ih =>
      obtain ⟨g,hg,hg0,hgd⟩ := ih (by omega)
      let a : ℝ := (((n+1:ℕ):ℝ)*d)
      let b : ℝ := (((n+2:ℕ):ℝ)*d)
      let j : Fin N := ⟨n+1,hn⟩
      have hae : 0≤a := by dsimp [a]; positivity
      have hab : a≤b := by dsimp [a,b]; push_cast; nlinarith
      have hbd : b-a=d := by dsimp [a,b]; push_cast; ring
      let v := fun t : ℝ => γ j (t-a)
      have he : g a=v a := by
        change g a=γ j (a-a)
        rw [sub_self]
        exact hgd.trans (hjoin ⟨n,by omega⟩ j rfl)
      have hv : SolvesOn v (Icc a b) := by
        have hi : {t:ℝ | t-a∈Icc 0 d}=Icc a b := by
          ext t; simp only [Set.mem_ofPred_eq,mem_Icc]
          constructor <;> intro ht <;> constructor <;> linarith [ht.1,ht.2]
        rw [←hi]
        exact translates_solution (hγ j) a
      refine ⟨joinAt a g v,?_,(joinAt_left _ _ hae).trans hg0,?_⟩
      · rw [←Icc_union_Icc_eq_Icc hae hab]
        exact solves_joinAt (fun _ hx => hx.2) (fun _ hx => hx.1)
          hg hv ⟨hae,le_rfl⟩ ⟨le_rfl,hab⟩ he
      · rw [joinAt_right _ _ hab he]
        change γ j (b-a)=γ j d
        rw [hbd]
  obtain ⟨g,hg,hg0,hgN⟩ := haux (N-1) (by omega)
  have hNe : N-1+1=N := by omega
  rw [hNe] at hg hgN
  exact ⟨g,hg,hg0,hgN⟩

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
