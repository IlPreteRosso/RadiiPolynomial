import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.FixedJetSound

/-! Soundness of the shared Taylor arithmetic for real jets. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting

private theorem fixed_sum_list_contains (l : List ℕ) {f : ℕ → FixedInterval} {g : ℕ → ℝ}
    (h : ∀ i, (f i).Contains (g i)) :
    ((l.map f).foldr FixedInterval.add (FixedInterval.point 0)).Contains ((l.map g).foldr (·+·) 0) := by
  induction l with
  | nil => simpa only [List.map_nil,List.foldr_nil,Rat.cast_zero] using FixedInterval.point_contains 0
  | cons j l ih =>
    simp only [List.map_cons,List.foldr_cons]
    exact FixedInterval.add_contains (h j) ih

theorem fixed_sum_contains {f : ℕ → FixedInterval} {g : ℕ → ℝ} (n : ℕ)
    (h : ∀ i, (f i).Contains (g i)) :
    (FixedInterval.art.sum n f).Contains (realArithmetic.sum n g) := by
  unfold Arithmetic.sum
  have H := fixed_sum_list_contains (List.range n) h
  simpa only [FixedInterval.art,realArithmetic,Rat.cast_zero] using H

theorem fixed_convolution_contains {f g : ℕ → FixedInterval} {u v : ℕ → ℝ}
    (hf : ∀ i, (f i).Contains (u i)) (hg : ∀ i, (g i).Contains (v i)) (n : ℕ) :
    (FixedInterval.art.convolution f g n).Contains (realArithmetic.convolution u v n) :=
  fixed_sum_contains (n+1) (fun i => FixedInterval.mul_contains (hf i) (hg (n-i)))

theorem fixed_fieldCoeff_contains {X : ℕ → Fin 3 → FixedInterval} {x : ℕ → Spatial}
    (hx : ∀ n i, (X n i).Contains (x n i)) (n : ℕ) (i : Fin 3) :
    (fieldCoeff FixedInterval.art X n i).Contains (fieldCoeff realArithmetic x n i) := by
  fin_cases i
  · exact FixedInterval.mul_contains (FixedInterval.point_contains 10)
      (FixedInterval.sub_contains (hx n 1) (hx n 0))
  · exact FixedInterval.sub_contains
      (FixedInterval.sub_contains (FixedInterval.mul_contains (FixedInterval.point_contains 28) (hx n 0)) (hx n 1))
      (fixed_convolution_contains (fun k=>hx k 0) (fun k=>hx k 2) n)
  · exact FixedInterval.sub_contains (fixed_convolution_contains (fun k=>hx k 0) (fun k=>hx k 1) n)
      (FixedInterval.mul_contains (FixedInterval.point_contains (8/3)) (hx n 2))

theorem fixed_variationCoeff_contains {C X : ℕ → Fin 3 → FixedInterval} {c x : ℕ → Spatial}
    (hc : ∀ n i, (C n i).Contains (c n i)) (hx : ∀ n i, (X n i).Contains (x n i))
    (n : ℕ) (i : Fin 3) :
    (variationCoeff FixedInterval.art C X n i).Contains (variationCoeff realArithmetic c x n i) := by
  fin_cases i
  · exact FixedInterval.mul_contains (FixedInterval.point_contains 10)
      (FixedInterval.sub_contains (hx n 1) (hx n 0))
  · exact FixedInterval.sub_contains
      (FixedInterval.sub_contains
        (FixedInterval.sub_contains (FixedInterval.mul_contains (FixedInterval.point_contains 28) (hx n 0)) (hx n 1))
        (fixed_convolution_contains (fun k=>hc k 2) (fun k=>hx k 0) n))
      (fixed_convolution_contains (fun k=>hc k 0) (fun k=>hx k 2) n)
  · exact FixedInterval.sub_contains
      (FixedInterval.add_contains
        (fixed_convolution_contains (fun k=>hc k 1) (fun k=>hx k 0) n)
        (fixed_convolution_contains (fun k=>hc k 0) (fun k=>hx k 1) n))
      (FixedInterval.mul_contains (FixedInterval.point_contains (8/3)) (hx n 2))

private def fixed_JetContains (v : Array (Fin 3 → FixedInterval)) (u : Array Spatial) : Prop :=
  v.size=u.size ∧ ∀ k i, (FixedInterval.art.coeff v k i).Contains (realArithmetic.coeff u k i)

private theorem fixed_jet_start {X : Fin 3 → FixedInterval} {x : Spatial}
    (h : ∀ i, (X i).Contains (x i)) : fixed_JetContains #[X] #[x] := by
  refine ⟨rfl,?_⟩
  intro k i
  cases k with
  | zero => exact h i
  | succ k =>
    unfold Arithmetic.coeff
    rw [Array.getElem?_eq_none (by simp),Array.getElem?_eq_none (by simp)]
    exact FixedInterval.point_contains 0

private theorem fixed_jet_push {V : Array (Fin 3 → FixedInterval)} {v : Array Spatial}
    {X : Fin 3 → FixedInterval} {x : Spatial}
    (hv : fixed_JetContains V v) (hx : ∀ i, (X i).Contains (x i)) :
    fixed_JetContains (V.push X) (v.push x) := by
  refine ⟨by rw [Array.size_push,Array.size_push,hv.1],?_⟩
  intro k i
  unfold Arithmetic.coeff
  simp only [Array.getElem?_push,hv.1]
  split_ifs
  · exact hx i
  · exact hv.2 k i

theorem fixed_stateJet_contains {H : FixedInterval} {h : ℝ} {X : Fin 3 → FixedInterval} {x : Spatial}
    (ht : H.Contains h) (hx : ∀ i, (X i).Contains (x i)) (d n : ℕ) (i : Fin 3) :
    (FixedInterval.art.coeff (stateJet FixedInterval.art H X d) n i).Contains
      (realArithmetic.coeff (stateJet realArithmetic h x d) n i) := by
  have aux (d : ℕ) : fixed_JetContains (stateJet FixedInterval.art H X d) (stateJet realArithmetic h x d) := by
    induction d with
    | zero => exact fixed_jet_start hx
    | succ d ih =>
      rw [stateJet,stateJet]
      apply fixed_jet_push ih
      intro j
      exact FixedInterval.mul_contains
        (FixedInterval.mul_contains ht (FixedInterval.point_contains (1/(d+1))))
        (fixed_fieldCoeff_contains ih.2 d j)
  exact (aux d).2 n i

theorem fixed_variationalJet_contains {H : FixedInterval} {h : ℝ} {C : ℕ → Fin 3 → FixedInterval} {c : ℕ → Spatial}
    (ht : H.Contains h) (hc : ∀ n i, (C n i).Contains (c n i)) (k : Fin 3) (d n : ℕ) (i : Fin 3) :
    (FixedInterval.art.coeff (variationalJet FixedInterval.art H C k d) n i).Contains
      (realArithmetic.coeff (variationalJet realArithmetic h c k d) n i) := by
  have aux (d : ℕ) : fixed_JetContains (variationalJet FixedInterval.art H C k d)
      (variationalJet realArithmetic h c k d) := by
    induction d with
    | zero => exact fixed_jet_start (fun i => FixedInterval.point_contains (if i=k then 1 else 0))
    | succ d ih =>
      rw [variationalJet,variationalJet]
      apply fixed_jet_push ih
      intro j
      exact FixedInterval.mul_contains
        (FixedInterval.mul_contains ht (FixedInterval.point_contains (1/(d+1))))
        (fixed_variationCoeff_contains hc ih.2 d j)
  exact (aux d).2 n i

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
