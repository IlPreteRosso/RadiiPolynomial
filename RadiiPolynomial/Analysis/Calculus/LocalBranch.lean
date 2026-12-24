import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# One smooth branch of solutions over a set of parameters

An existence proof with a uniqueness region gives a solution `x` of `Z t x` for each single
parameter `t`. This module passes from these separate solutions to one function of the parameter
and shows that the function is as smooth as the local solution curves. `Z : T → E → Prop` is any
relation; `Z t x` is usually `F t x = 0`.

* `select` chooses one value for each parameter from a locally finite closed cover. Near each chosen
  point the graph of the selection contains all solutions over the cover (`Isolated`).
* `Isolated.eventuallyEq` identifies the selection with every solution curve through the chosen
  point that is continuous there. `Isolated.contDiffWithinAt` gives its smoothness from a smooth
  local solution curve (`LocalRoot`).
* `LocalRoot.of_isInvertible` obtains the local curve from the implicit function theorem.
* `smoothBalls` states the result for balls with moving centres and radii.
* `polygon` states it for a polygon of centres over consecutive parameter intervals. The caller
  supplies the solution, its uniqueness and its local curve at each parameter; the cover of the
  interval and the agreement at common endpoints are proved here.

`LocalRoot` asks for a solution curve on a whole neighbourhood of the parameter, also at an end of
the parameter interval. The selected function is smooth on the covered set; nothing is said outside.
The first end consumer is `Examples/FiniteDimensional/Lorenz84`.
-/

open Metric Filter Topology Set
open scoped ContDiff

namespace RadiiPolynomial.LocalBranch

variable {T E I : Type*}

/-- Near `(p, g p)`, every solution `Z q x` over a parameter `q ∈ U` lies on the graph of `g`. This
is a condition on the solutions; continuity of `g` is not assumed. -/
def Isolated [TopologicalSpace T] [TopologicalSpace E] (Z : T → E → Prop) (U : Set T) (g : T → E)
    (p : T) : Prop :=
  ∀ᶠ q in 𝓝[U ×ˢ univ] (p, g p), Z q.1 q.2 → q.2 = g q.1

section Selection

variable [TopologicalSpace T] [TopologicalSpace E] {U : Set T} {g : T → E} {Z : T → E → Prop}
  {p : T}

/-- If solutions near `(p, g p)` lie on the graph of `g`, then every solution curve `φ` over `U`
with `φ p = g p` that is continuous at `p` within `U` agrees with `g` on `U` near `p`. -/
theorem Isolated.eventuallyEq (h : Isolated Z U g p) {φ : T → E} (he : φ p = g p)
    (hc : ContinuousWithinAt φ U p) (hz : ∀ᶠ q in 𝓝[U] p, Z q (φ q)) : g =ᶠ[𝓝[U] p] φ := by
  have ht : Tendsto (fun t => (t, φ t)) (𝓝[U] p) (𝓝[U ×ˢ univ] (p, g p)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨?_, eventually_mem_nhdsWithin.mono fun t ht => ⟨ht, trivial⟩⟩
    simpa only [id, he] using (continuousWithinAt_id.prodMk hc).tendsto
  filter_upwards [ht.eventually h, hz] with t h1 h2
  exact (h1 h2).symm

/-- **Selection.** Let `S i` be a locally finite family of closed parameter sets. For `t ∈ S i` let
the region `inR i t` contain a solution that is the only one in the comparison region `cmp i t`.
At a parameter of two sets, let one of the two regions `inR` lie in the comparison region of the
other set. Let each solution in `inR i t` have a neighbourhood over `S i` that lies in the
comparison regions. Then one function `g` takes all these values, and near each `(t, g t)` its graph
contains all solutions over the union. `R` is a further property of the solutions that is kept. -/
theorem select [Nonempty E] {S : I → Set T} {inR cmp : I → T → Set E} {R : I → T → E → Prop}
    (hLF : LocallyFinite S) (hS : ∀ i, IsClosed (S i))
    (point : ∀ i, ∀ t ∈ S i, ∃ x ∈ inR i t, Z t x ∧ R i t x ∧ ∀ y ∈ cmp i t, Z t y → y = x)
    (meeting : ∀ i j, ∀ t ∈ S i, t ∈ S j → inR i t ⊆ cmp j t ∨ inR j t ⊆ cmp i t)
    (room : ∀ i, ∀ t ∈ S i, ∀ x ∈ inR i t, Z t x →
      ∀ᶠ q in 𝓝[S i ×ˢ univ] (t, x), q.2 ∈ cmp i q.1) :
    ∃ g : T → E, (∀ t ∈ ⋃ i, S i, Isolated Z (⋃ i, S i) g t) ∧
      ∀ i, ∀ t ∈ S i, g t ∈ inR i t ∧ Z t (g t) ∧ R i t (g t) ∧
        ∀ y ∈ cmp i t, Z t y → y = g t := by
  classical
  have all : ∀ t, ∃ x, ∀ i, t ∈ S i →
      x ∈ inR i t ∧ Z t x ∧ R i t x ∧ ∀ y ∈ cmp i t, Z t y → y = x := by
    intro t
    by_cases h : ∃ i, t ∈ S i
    · obtain ⟨i, hi⟩ := h
      obtain ⟨x, hx, hz, _, hu⟩ := point i t hi
      refine ⟨x, fun j hj => ?_⟩
      obtain ⟨y, hy, hyz, hr, hv⟩ := point j t hj
      have eq : y = x := (meeting i j t hi hj).elim
        (fun h => (hv _ (h hx) hz).symm) (fun h => hu _ (h hy) hyz)
      exact eq ▸ ⟨hy, hyz, hr, hv⟩
    · exact ⟨Classical.arbitrary E, fun i hi => (h ⟨i, hi⟩).elim⟩
  choose g hg using all
  refine ⟨g, fun t _ => ?_, fun i t hi => hg t i hi⟩
  have near (i : I) : ∀ᶠ q in 𝓝 (t, g t), q.1 ∈ S i → q.2 ∈ cmp i q.1 := by
    by_cases hi : t ∈ S i
    · have h := room i t hi (g t) (hg t i hi).1 (hg t i hi).2.1
      exact (eventually_nhdsWithin_iff.mp h).mono fun _ hq hi' => hq ⟨hi', trivial⟩
    · filter_upwards [continuousAt_fst.eventually ((hS i).isOpen_compl.mem_nhds hi)] with q hq hi'
      exact (hq hi').elim
  obtain ⟨V, hV, hfin⟩ := hLF t
  have hall := (eventually_all_finite hfin).mpr fun i _ => near i
  filter_upwards [nhdsWithin_le_nhds hall, nhdsWithin_le_nhds (continuousAt_fst.eventually hV),
    self_mem_nhdsWithin] with q hq hm hs hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hs.1
  exact (hg q.1 i hi).2.2.2 _ (hq i ⟨q.1, hi, hm⟩ hi) hz

end Selection

section Smooth

variable [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Z : T → E → Prop} {U : Set T} {n : ℕ∞ω} {t : T} {x : E}

/-- There is a solution curve through `(t, x)` that is `C^n` at `t` and solves `Z` for all
parameters in a neighbourhood of `t` in the whole parameter space. This is asked also when `t` is an
end of the parameter interval of interest. -/
def LocalRoot (n : ℕ∞ω) (Z : T → E → Prop) (t : T) (x : E) : Prop :=
  ∃ φ : T → E, ContDiffAt ℝ n φ t ∧ φ t = x ∧ ∀ᶠ t' in 𝓝 t, Z t' (φ t')

/-- If solutions near `(t, g t)` lie on the graph of `g` and a `C^n` solution curve passes through
this point, then `g` is `C^n` at `t` within `U`. -/
theorem Isolated.contDiffWithinAt {g : T → E} (h : Isolated Z U g t)
    (hl : LocalRoot n Z t (g t)) : ContDiffWithinAt ℝ n g U t := by
  obtain ⟨φ, hφ, he, hz⟩ := hl
  exact hφ.contDiffWithinAt.congr_of_eventuallyEq
    (h.eventuallyEq he hφ.continuousAt.continuousWithinAt (nhdsWithin_le_nhds hz)) he.symm

/-- **One smooth branch in moving balls.** Over each set `S i` of a locally finite closed family,
let the centre `c i` and the radius `r i` be continuous. For `t ∈ S i` let the region `small i t`,
inside the open ball, contain a solution that is the only one in the closed ball and lies on a `C^n`
local solution curve. At a parameter of two sets, let one of the two regions lie in the closed ball
of the other set. Then one function takes all these values and is `C^n` on the union. -/
theorem smoothBalls {S : I → Set T} {c : I → T → E} {r : I → T → ℝ} {small : I → T → Set E}
    (hLF : LocallyFinite S) (hS : ∀ i, IsClosed (S i))
    (hc : ∀ i, ContinuousOn (c i) (S i)) (hr : ∀ i, ContinuousOn (r i) (S i))
    (inside : ∀ i, ∀ t ∈ S i, small i t ⊆ ball (c i t) (r i t))
    (meet : ∀ i j, ∀ t ∈ S i, t ∈ S j →
      small i t ⊆ closedBall (c j t) (r j t) ∨ small j t ⊆ closedBall (c i t) (r i t))
    (point : ∀ i, ∀ t ∈ S i, ∃ x ∈ small i t, Z t x ∧
      (∀ y ∈ closedBall (c i t) (r i t), Z t y → y = x) ∧ LocalRoot n Z t x) :
    ∃ g : T → E, ContDiffOn ℝ n g (⋃ i, S i) ∧ ∀ i, ∀ t ∈ S i,
      Z t (g t) ∧ g t ∈ small i t ∧ ∀ y ∈ closedBall (c i t) (r i t), Z t y → y = g t := by
  have room (i) (p) (hp : p ∈ S i) (z) (hz : z ∈ small i p) (_ : Z p z) :
      ∀ᶠ q in 𝓝[S i ×ˢ univ] (p, z), q.2 ∈ closedBall (c i q.1) (r i q.1) := by
    have hd : ContinuousWithinAt (fun q : T × E => dist q.2 (c i q.1)) (S i ×ˢ univ) (p, z) :=
      continuousWithinAt_snd.dist ((hc i p hp).comp continuousWithinAt_fst (fun _ h => h.1))
    have hv : ContinuousWithinAt (fun q : T × E => r i q.1) (S i ×ˢ univ) (p, z) :=
      (hr i p hp).comp continuousWithinAt_fst (fun _ h => h.1)
    exact (hd.eventually_lt hv (inside i p hp hz)).mono fun _ hy => hy.le
  have data (i) (p) (hp : p ∈ S i) : ∃ x ∈ small i p, Z p x ∧ LocalRoot n Z p x ∧
      ∀ y ∈ closedBall (c i p) (r i p), Z p y → y = x := by
    obtain ⟨x, hx, hz, hu, hl⟩ := point i p hp
    exact ⟨x, hx, hz, hl, hu⟩
  obtain ⟨g, hg, ht⟩ := select (R := fun _ => LocalRoot n Z) (Z := Z)
    (cmp := fun i p => closedBall (c i p) (r i p)) hLF hS data meet room
  refine ⟨g, fun p hp => ?_, fun i p hi => ⟨(ht i p hi).2.1, (ht i p hi).1, (ht i p hi).2.2.2⟩⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  exact (hg p hp).contDiffWithinAt (ht i p hi).2.2.1

end Smooth

section Implicit

variable {F : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A zero `x` of `f p` lies on a `C^n` local solution curve, if `f` is jointly `C^n` at `(p, x)`,
`n ≠ 0`, and the derivative of `f p` at `x` is invertible. Completeness of `F` is not asked; it
follows from the invertible derivative. -/
theorem LocalRoot.of_isInvertible {n : ℕ∞ω} (hn : n ≠ 0) {f : T → E → F} {p : T} {x : E}
    (hs : ContDiffAt ℝ n (Function.uncurry f) (p, x)) (hz : f p x = 0)
    (hd : (fderiv ℝ (f p) x).IsInvertible) : LocalRoot n (fun t y => f t y = 0) p x := by
  obtain ⟨e, _⟩ := id hd
  have : CompleteSpace F := (completeSpace_congr (e := e.toEquiv) e.isUniformEmbedding).1 ‹_›
  have hi : (fderiv ℝ (Function.uncurry f) (p, x) ∘L .inr ℝ T E).IsInvertible := by
    have hh := (hs.differentiableAt hn).hasFDerivAt.comp x (hasFDerivAt_prodMk_right p x)
    rw [← hh.fderiv]
    exact hd
  refine ⟨_, hs.contDiffAt_implicitFunction hn hi, hs.implicitFunction_apply_self hn hi, ?_⟩
  exact (hs.eventually_apply_implicitFunction hn hi).mono fun _ h => h.trans hz

end Implicit

section Polygon

variable {N : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E] (node : Fin (N + 1) → ℝ)
  (v : Fin (N + 1) → E)

/-- The parameter interval between the nodes `k` and `k + 1`. -/
def panel (k : Fin N) : Set ℝ := Icc (node k.castSucc) (node k.succ)

/-- The point at the parameter `t` of the affine function with the values `v k` and `v (k + 1)` at
the nodes `k` and `k + 1`, which must differ. -/
noncomputable def line (k : Fin N) (t : ℝ) : E :=
  v k.castSucc +
    ((t - node k.castSucc) / (node k.succ - node k.castSucc)) • (v k.succ - v k.castSucc)

private theorem covered (hn : 0 < N) :
    Icc (node 0) (node (Fin.last N)) ⊆ ⋃ k, panel node k := by
  intro t ht
  rw [mem_iUnion]
  by_contra! h
  have hl (i : Fin (N + 1)) : node i ≤ t := Fin.induction (motive := fun i => node i ≤ t) ht.1
    (fun k hk => (not_le.mp fun he => h k ⟨hk, he⟩).le) i
  let j : Fin N := ⟨N - 1, by omega⟩
  have hj : j.succ = Fin.last N := Fin.ext (by simp only [Fin.val_succ, j, Fin.val_last]; omega)
  exact h j ⟨hl _, by rw [hj]; exact ht.2⟩

private theorem joined (inc : ∀ k : Fin N, node k.castSucc < node k.succ) {i j : Fin N} {t : ℝ}
    (hi : t ∈ panel node i) (hj : t ∈ panel node j) : line node v i t = line node v j t := by
  have hs : StrictMono node := Fin.strictMono_iff_lt_succ.mpr inc
  wlog h : i < j generalizing i j
  · rcases lt_or_eq_of_le (le_of_not_gt h) with h' | rfl
    · exact (this hj hi h').symm
    · rfl
  have h1 := hs.monotone (Fin.succ_le_castSucc_iff.mpr h)
  have ht := le_antisymm hi.2 (h1.trans hj.1)
  have h2 := hs.injective (le_antisymm h1 (hj.1.trans hi.2))
  have hl : line node v i t = v i.succ := by
    simp [line, ht, div_self (sub_pos.mpr (inc i)).ne']
  rw [hl, h2]
  simp [line, ht, h2]

/-- **One smooth branch along a polygon.** Let `node 0 < ⋯ < node N` and let the centres run along
the polygon with the vertices `v k` (`line`), with one radius `r k` on each parameter interval. At
each parameter of the interval `k`, its two ends included, let the open ball contain a solution that
is the only one in the closed ball and lies on a `C^n` local solution curve. Then one function is
`C^n` on `[node 0, node N]`, and at each parameter of each interval its value solves `Z`, lies in
the open ball and is the only solution in the closed ball. There is no additional compatibility
condition at shared endpoints.

`LocalRoot` is two-sided at every parameter of each interval, its ends included. So a solution curve
on a whole neighbourhood is an input even at `node 0` and `node N`, while the function has
regularity only on the covered interval `[node 0, node N]`.

For `N = 0` there is no interval. The statement then gives smoothness on the single point `node 0`,
and no equation, enclosure or uniqueness assertion. -/
theorem polygon {n : ℕ∞ω} {Z : ℝ → E → Prop} (r : Fin N → ℝ)
    (inc : ∀ k : Fin N, node k.castSucc < node k.succ)
    (point : ∀ k, ∀ t ∈ panel node k, ∃ x ∈ ball (line node v k t) (r k), Z t x ∧
      (∀ y ∈ closedBall (line node v k t) (r k), Z t y → y = x) ∧ LocalRoot n Z t x) :
    ∃ g : ℝ → E, ContDiffOn ℝ n g (Icc (node 0) (node (Fin.last N))) ∧
      ∀ k, ∀ t ∈ panel node k, Z t (g t) ∧ g t ∈ ball (line node v k t) (r k) ∧
        ∀ y ∈ closedBall (line node v k t) (r k), Z t y → y = g t := by
  rcases N.eq_zero_or_pos with rfl | hn
  · exact ⟨fun _ => 0, contDiffOn_const, fun k => k.elim0⟩
  have hc (k : Fin N) : ContinuousOn (line node v k) (panel node k) := by
    apply Continuous.continuousOn
    unfold line
    fun_prop (disch := exact (sub_pos.mpr (inc k)).ne')
  obtain ⟨g, hg, hr⟩ := smoothBalls (n := n) (Z := Z) (S := panel node) (c := line node v)
    (r := fun k _ => r k) (small := fun k t => ball (line node v k t) (r k))
    (locallyFinite_of_finite _) (fun _ => isClosed_Icc) hc (fun _ => continuousOn_const)
    (fun _ _ _ => Subset.rfl)
    (fun i j t hi hj => by
      rw [joined node v inc hi hj]
      exact (le_total (r i) (r j)).imp
        (fun h => ball_subset_closedBall.trans (closedBall_subset_closedBall h))
        fun h => ball_subset_closedBall.trans (closedBall_subset_closedBall h)) point
  exact ⟨g, hg.mono (covered node hn), hr⟩

end Polygon

end RadiiPolynomial.LocalBranch
