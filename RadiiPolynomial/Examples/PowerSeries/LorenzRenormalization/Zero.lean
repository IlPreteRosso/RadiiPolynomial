import RadiiPolynomial.Core.FixedPoint
import RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization.Equation

/-!
# A renormalization operator for Lorenz maps: a zero near the centre

The approximate inverse `Aop` has the 20 by 20 head `mQ` and the diagonal `1 / lam0` outside. For
states within `rad` of the centre, `defect_le` gives `‖I - A T‖ ≤ 1/2` from the finite checks of the
columns, and `exists_zero` gives a zero of `G` in this ball by the contraction `x ↦ x - A (G x)`.
-/

noncomputable section

namespace RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization

open RadiiPolynomial RadiiPolynomial.lpOneAlg.BlockReturn

/-- The head: degrees below ten in both components. -/
def L : Layout (Fin 2 × ℕ) 20 where
  head := ⟨fun j => (comp10 j, deg10 j), fun i j h => by
    have h1 : i.val / 10 = j.val / 10 := congrArg (fun p : Fin 2 × ℕ => p.1.val) h
    have h2 : i.val % 10 = j.val % 10 := congrArg Prod.snd h
    exact Fin.ext (by omega)⟩
  index p := if h : p.2 < 10 then some ⟨10 * p.1.val + p.2, by omega⟩ else none
  index_head j := by
    have h : deg10 j < 10 := Nat.mod_lt _ (by norm_num)
    refine (dite_eq_left h).trans (congrArg some (Fin.ext ?_))
    show 10 * (j.val / 10) + j.val % 10 = j.val
    omega
  head_index := by
    rintro ⟨i, k⟩ j h
    by_cases hk : k < 10
    · simp only [hk, dite_true, Option.some.injEq] at h
      subst h
      refine Prod.ext (Fin.ext ?_) ?_ <;> simp only [Function.Embedding.coeFn_mk, comp10, deg10] <;>
        omega
    · simp [hk] at h

theorem L_head (j : Fin 20) : L.head j = (comp10 j, deg10 j) := rfl

theorem L_tail {p : Fin 2 × ℕ} (h : L.index p = none) : 10 ≤ p.2 := by
  by_contra hk
  simp [L, not_le.mp hk] at h

/-- The head matrix over the reals. -/
def MR : Matrix (Fin 20) (Fin 20) ℝ := fun i j => (mQ i j : ℝ)

/-- The diagonal of the approximate inverse outside the head. -/
def dg : Fin 2 × ℕ → ℝ := fun _ => (lam0 : ℝ)⁻¹

theorem dg_le (p : Fin 2 × ℕ) : ‖dg p‖ * W p ≤ (CA : ℝ) * W p := by
  norm_num [dg, lam0, CA]

/-- The approximate inverse. -/
def Aop : Y →L[ℝ] Y := blockCLM W W L MR dg ⟨CA, fun p _ => dg_le p⟩

theorem CA_nonneg : (0 : ℝ) ≤ CA := by norm_num [CA]

theorem norm_Aop : ‖Aop‖ ≤ (CA : ℝ) :=
  norm_blockCLM_le W W L MR dg _ _ CA_nonneg (fun j => by
    show ∑ i, ‖(mQ i j : ℝ)‖ * (1 : ℝ) ≤ CA * 1
    simp only [mul_one, Real.norm_eq_abs]
    exact_mod_cast c_A j) (fun p _ => dg_le p)

theorem norm_Aop_apply (z : Y) {e : ℝ} (h : ‖z‖ ≤ e) : ‖Aop z‖ ≤ CA * e :=
  (Aop.le_opNorm z).trans (mul_le_mul norm_Aop h (norm_nonneg _) CA_nonneg)

theorem sum_inj_pr (z : Y) : ∑ i, inj i (pr i z) = z := by
  have h : ∑ i, (inj i).comp (pr i) = ContinuousLinearMap.id ℝ Y :=
    lpOneAlg.continuousLinearMap_ext fun m => by
      simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, pr_single,
        ContinuousLinearMap.id_apply]
      rw [Finset.sum_eq_single m.1]
      · simp [inj_pow]
      · intro i _ hi; simp [Ne.symm hi]
      · simp
  simpa using congr($h z)

theorem sum_head {V : Type*} [AddCommMonoid V] (g : Fin 2 → ℕ → V) :
    ∑ j : Fin 20, g (comp10 j) (deg10 j) = ∑ i, ∑ k ∈ Finset.range 10, g i k := by
  let e : Fin 2 × Fin 10 ≃ Fin 20 := finProdFinEquiv
  have he (i : Fin 2) (k : Fin 10) : (e (i, k)).val = k.val + 10 * i.val := rfl
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun k => g i k) 10]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : comp10 (e (i, k)) = i := Fin.ext (by simp only [comp10, he]; omega)
  have h2 : deg10 (e (i, k)) = k.val := by simp only [deg10, he]; omega
  rw [h1, h2]

theorem split_add (a b : Y) : a = b + (a - b) := by abel

/-- The two families of columns, for any choice of the head vectors. -/
theorem defect_of_cols (S : Y →L[ℝ] Y) (n : Fin 20 → Fin 20 → ℝ)
    (hh : ∀ j, ∑ i, ‖(if i = j then 1 else 0) - ∑ k, MR i k * n j k‖ +
      ‖Aop (S (lpOneAlg.single (L.head j) 1) - embed W L (n j))‖ ≤ (Zq : ℝ))
    (ht : ∀ q, L.index q = none →
      ‖Aop (S (lpOneAlg.single q 1) - (lam0 : ℝ) • lpOneAlg.single q 1)‖ ≤ (Zq : ℝ)) :
    ‖ContinuousLinearMap.id ℝ Y - Aop.comp S‖ ≤ (Zq : ℝ) :=
  norm_defect_le W W L MR dg _ S Zq (by norm_num [Zq]) n
    (fun j => S (lpOneAlg.single (L.head j) 1) - embed W L (n j)) (fun j => split_add _ _)
    (fun j => by simpa only [mul_one, Aop] using hh j) (fun _ => (lam0 : ℝ))
    (fun q => S (lpOneAlg.single q 1) - (lam0 : ℝ) • lpOneAlg.single q 1)
    (fun q _ => split_add _ _) (fun q _ => inv_mul_cancel₀ (by norm_num [lam0]))
    (fun q hq => by simpa only [mul_one, Aop] using ht q hq)

section Columns

variable {x y : Y} (hx : Near cen rad x) (hy : Near cen rad y)

theorem T_eq (z : Y) : T x y z = ∑ i, inj i (TC x y i z) := by
  simp only [T, _root_.sum_apply, ContinuousLinearMap.comp_apply]

theorem norm_sum_inj_le (u : Fin 2 → A) {e₀ e₁ : ℝ} (h0 : ‖u 0‖ ≤ e₀) (h1 : ‖u 1‖ ≤ e₁) :
    ‖∑ i, inj i (u i)‖ ≤ e₀ + e₁ := by
  rw [Fin.sum_univ_two]
  exact (norm_add_le _ _).trans (add_le_add ((norm_inj_le _ _).trans h0)
    ((norm_inj_le _ _).trans h1))

/-- The head vector of a column, as a pair of polynomials. -/
theorem embed_eq (j : Fin 20) (B₀ B₁ : Ball) :
    embed W L (fun k => (nQ j B₀ B₁ k : ℝ)) =
      ∑ i, inj i ((lam0 : ℝ) • pr i (lpOneAlg.single (comp10 j, deg10 j) 1) +
        ∑ k ∈ Finset.range 10, (((pick B₀ B₁ i).p.getD k 0 : ℚ) : ℝ) • Xg ^ k) := by
  have h1 : ∀ k : Fin 20, (lpOneAlg.single (L.head k) ((nQ j B₀ B₁ k : ℚ) : ℝ) : Y) =
      (if k = j then (lam0 : ℝ) • (lpOneAlg.single (comp10 j, deg10 j) 1 : Y) else 0) +
      (((pick B₀ B₁ (comp10 k)).p.getD (deg10 k) 0 : ℚ) : ℝ) •
        (lpOneAlg.single (comp10 k, deg10 k) 1 : Y) := fun k => by
    rw [lpOneAlg.single_smul, L_head, nQ, Rat.cast_add, add_smul]
    split
    · next h => rw [h]
    · rw [Rat.cast_zero, zero_smul]
  rw [embed, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j),
    sum_head fun i k => (((pick B₀ B₁ i).p.getD k 0 : ℚ) : ℝ) • (lpOneAlg.single (i, k) 1 : Y)]
  simp only [map_add, map_smul, map_sum, inj_pow, Finset.sum_add_distrib, ← Finset.smul_sum,
    sum_inj_pr]

include hx hy

theorem head_rem (j : Fin 20) :
    ‖T x y (lpOneAlg.single (L.head j) 1) - embed W L (fun k =>
      (nQ j (remF (comp10 j) (deg10 j) 0) (remF (comp10 j) (deg10 j) 1) k : ℝ))‖ ≤
      ((tailB (remF (comp10 j) (deg10 j) 0) + tailB (remF (comp10 j) (deg10 j) 1) : ℚ) : ℝ) := by
  rw [embed_eq, T_eq, L_head, ← Finset.sum_sub_distrib, Rat.cast_add]
  simp only [← map_sub]
  have key (i : Fin 2) : ‖TC x y i (lpOneAlg.single (comp10 j, deg10 j) 1) -
      ((lam0 : ℝ) • pr i (lpOneAlg.single (comp10 j, deg10 j) 1) +
        ∑ k ∈ Finset.range 10,
          (((remF (comp10 j) (deg10 j) i).p.getD k 0 : ℚ) : ℝ) • Xg ^ k)‖ ≤
      (tailB (remF (comp10 j) (deg10 j) i) : ℝ) := by
    have h1 : Mem Xg (remF (comp10 j) (deg10 j) i)
        (TC x y i (lpOneAlg.single (comp10 j, deg10 j) 1) -
          (lam0 : ℝ) • pr i (lpOneAlg.single (comp10 j, deg10 j) 1)) :=
      mem_rem c_ok hx hy (col_fin (comp10 j) (deg10 j)) i
    rw [Mem, ev_split _ 10] at h1
    have h2 : ‖Xg ^ 10 * ev Xg ((remF (comp10 j) (deg10 j) i).p.drop 10)‖ ≤
        (l1 ((remF (comp10 j) (deg10 j) i).p.drop 10) : ℝ) := by
      refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans
        (norm_ev_le norm_Xg _))
      exact (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) norm_Xg)
    rw [tailB, Rat.cast_add]
    refine le_trans (le_of_eq (congrArg norm ?_)) ((norm_add_le _ _).trans (add_le_add h2 h1))
    abel
  exact norm_sum_inj_le _ (key 0) (key 1)

theorem tail_rem {i₀ : Fin 2} {k : ℕ} {col : Fin 2 → Ball → Ball}
    (hcol : ∀ i U u, Mem Xg U u → (mag U : ℝ) < 1 →
      Mem Xg (col i U) (comp u (pr i (lpOneAlg.single (i₀, k) 1))))
    (hc : CA * (mag (remB cen rad lam0 i₀ col 0) + mag (remB cen rad lam0 i₀ col 1)) ≤ Zq) :
    ‖Aop (T x y (lpOneAlg.single (i₀, k) 1) - (lam0 : ℝ) • lpOneAlg.single (i₀, k) 1)‖ ≤
      (Zq : ℝ) := by
  have h : T x y (lpOneAlg.single (i₀, k) 1) - (lam0 : ℝ) • lpOneAlg.single (i₀, k) 1 =
      ∑ i, inj i (TC x y i (lpOneAlg.single (i₀, k) 1) -
        (lam0 : ℝ) • pr i (lpOneAlg.single (i₀, k) 1)) := by
    simp only [map_sub, map_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_inj_pr, T_eq]
  have h1 := norm_sum_inj_le (fun i => TC x y i (lpOneAlg.single (i₀, k) 1) -
      (lam0 : ℝ) • pr i (lpOneAlg.single (i₀, k) 1))
    ((mem_rem c_ok hx hy hcol 0).norm_le norm_Xg) ((mem_rem c_ok hx hy hcol 1).norm_le norm_Xg)
  rw [h]
  refine (norm_Aop_apply _ h1).trans ?_
  exact_mod_cast hc

/-- `‖I - A T‖ ≤ 1/2` for every pair of states near the centre. -/
theorem defect_le : ‖ContinuousLinearMap.id ℝ Y - Aop.comp (T x y)‖ ≤ (Zq : ℝ) := by
  refine defect_of_cols (T x y)
    (fun j k => (nQ j (remF (comp10 j) (deg10 j) 0) (remF (comp10 j) (deg10 j) 1) k : ℝ))
    (fun j => ?_) (fun q hq => ?_)
  · have h1 := of_decide_eq_true (c_head j)
    have h2 := norm_Aop_apply _ (head_rem hx hy j)
    have h3 : ((∑ i : Fin 20, |(if i = j then 1 else 0) - ∑ k : Fin 20, mQ i k *
        nQ j (remF (comp10 j) (deg10 j) 0) (remF (comp10 j) (deg10 j) 1) k| +
        CA * (tailB (remF (comp10 j) (deg10 j) 0) + tailB (remF (comp10 j) (deg10 j) 1)) : ℚ) : ℝ)
        ≤ Zq := Rat.cast_le.mpr h1
    rw [Rat.cast_add, Rat.cast_mul] at h3
    refine le_trans (add_le_add (le_of_eq ?_) h2) h3
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 : ((if i = j then 1 else 0 : ℚ) : ℝ) = if i = j then 1 else 0 := by split <;> simp
    rw [h4]
    exact Real.norm_eq_abs _
  · obtain ⟨i₀, k⟩ := q
    have hk : 10 ≤ k := L_tail hq
    by_cases h20 : 20 ≤ k
    · exact tail_rem hx hy (col_inf i₀ h20) (of_decide_eq_true (c_inf i₀))
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact tail_rem hx hy (col_fin i₀ (10 + m)) (of_decide_eq_true (c_tail i₀ ⟨m, by omega⟩))

end Columns

/-- The centre. -/
def ctr : Y := ∑ i, inj i (ev Xg (cen i))

theorem pr_ctr (i : Fin 2) : pr i ctr = ev Xg (cen i) := by
  rw [ctr, map_sum, Finset.sum_congr rfl fun j _ => pr_inj i j _]
  simp

theorem near_of_mem {x : Y} (hx : x ∈ Metric.closedBall ctr (rad : ℝ)) : Near cen rad x :=
  fun i => by
  show ‖pr i x - ev Xg (cen i)‖ ≤ (rad : ℝ)
  rw [← pr_ctr, ← map_sub]
  exact (norm_pr_le _ _).trans (mem_closedBall_iff_norm.mp hx)

theorem norm_G_ctr : ‖Aop (G ctr)‖ ≤ (Yq : ℝ) := by
  have h0 : Near cen 0 ctr := fun i => by simp [Mem, pr_ctr]
  have h1 := norm_sum_inj_le (res ctr) ((mem_res c_ok0 h0 0).norm_le norm_Xg)
    ((mem_res c_ok0 h0 1).norm_le norm_Xg)
  refine (norm_Aop_apply _ h1).trans ?_
  exact_mod_cast c_Y

/-- Existence of a zero in the ball of radius `10⁻⁹`. -/
theorem exists_zero : ∃ x : Y, Near cen rad x ∧ G x = 0 := by
  have hr : (0 : ℝ) < rad := by norm_num [rad]
  have hinj : Function.Injective Aop :=
    blockCLM_injective_of_defect W W L MR dg _ (T ctr ctr)
      ((defect_le (near_of_mem (Metric.mem_closedBall_self hr.le))
        (near_of_mem (Metric.mem_closedBall_self hr.le))).trans_lt (by norm_num [Zq]))
  have hball : (Yq : ℝ) + Zq * rad ≤ rad := by norm_num [Yq, Zq, rad]
  obtain ⟨x, hx, hG, -⟩ := exists_solution_of_ball_contraction
    (T := fun x : Y => x - Aop (G x)) (P := fun x => G x = 0) (c := ctr) (r := (rad : ℝ))
    (q := (Zq : ℝ)) (Y := (Yq : ℝ)) hr.le (by norm_num [Zq])
    (by simpa [dist_eq_norm] using norm_G_ctr) hball
    (fun x hx y hy => by
      have h1 : x - Aop (G x) - (y - Aop (G y)) =
          (ContinuousLinearMap.id ℝ Y - Aop.comp (T x y)) (x - y) := by
        rw [_root_.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
          ← G_sub c_ok (near_of_mem hx) (near_of_mem hy), map_sub]
        abel
      rw [dist_eq_norm, dist_eq_norm, h1]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (defect_le (near_of_mem hx) (near_of_mem hy)) (norm_nonneg _)))
    (by norm_num [Zq])
    (fun x _ hfix => hinj (by rw [map_zero]; exact sub_eq_self.mp hfix))
    (fun y _ hy => by simp [show G y = 0 from hy])
  exact ⟨x, near_of_mem (Metric.closedBall_subset_closedBall hball hx), hG⟩

end RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization
