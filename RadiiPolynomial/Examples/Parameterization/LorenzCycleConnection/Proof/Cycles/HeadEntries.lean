import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DerivativeScalars

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
noncomputable section

def symbolNum (v : Array GI) (n : Fin 2) (k : ℤ) : GI :=
  ⟨6*n.val*(exponent v),6*k*(frequency v)⟩

def rowNumber (v : Array GI) (gs : Array Gauge) (p q : Slot) : GI := match q with
  | .frequency => 3*(scale:GI)*gaugeNum gs[0]! p
  | .rate => 3*(scale:GI)*gaugeNum gs[1]! p
  | .mode b c l => match p with
    | .frequency => (⟨0,6*l⟩:GI)*fieldAt v b c l
    | .rate => 6*(b.val:GI)*fieldAt v b c l
    | .mode n j k =>
      (if n=b ∧ j=c ∧ k=l then symbolNum v n k else 0) + Joff v n j b c (l-k)

private theorem scaled_symbol (v : Array GI) (n : Fin 2) (k : ℤ) :
    (symbolNum v n k:ℂ)/(jacDen:ℂ) = tailSymbol v n k := by
  unfold symbolNum tailSymbol
  apply Complex.ext
  · rw [Complex.div_natCast_re,GaussianInt.re_toComplex]
    simp only [jacDen,Nat.cast_mul,Nat.cast_ofNat,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    ring
  · rw [Complex.div_natCast_im,GaussianInt.im_toComplex]
    simp only [jacDen,Nat.cast_mul,Nat.cast_ofNat,Int.cast_mul,Int.cast_ofNat]
    ring

private theorem scaled_freq (l : ℤ) (z : GI) :
    ((⟨0,6*l⟩*z:GI):ℂ)/(jacDen:ℂ) = Complex.I*(l:ℂ)*((z:ℂ)/(scale:ℂ)) := by
  have hi : ((⟨0,6*l⟩:GI):ℂ) = 6*Complex.I*(l:ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rw [map_mul,hi];simp [jacDen];ring

theorem raw_entry_number (o : Label) (p q : Slot) :
    rowCoeff q (rawJac o (stateAtom p)) = (rowNumber (center o) (gauges o) p q:ℂ)/(jacDen:ℂ) := by
  have hs : (scale:ℂ)≠0 := by norm_num [scale]
  cases q with
  | frequency | rate =>
    rw [scalar_output_entry o _ _ (by simp)]
    simp [rowNumber,jacDen,map_ofNat];field_simp; ring
  | mode b c l =>
    cases p with
    | frequency =>
      rw [scalar_input_entry o _ (by simp)]
      simp only [ite_true]
      exact (scaled_freq l (fieldAt (center o) b c l)).symm
    | rate =>
      rw [scalar_input_entry o _ (by simp)]
      simp [rowNumber,jacDen,map_ofNat];field_simp
    | mode n j k =>
      rw [raw_mode_entry,rowNumber,map_add,add_div]
      by_cases h:n=b ∧ j=c ∧ k=l <;> simp [h,scaled_symbol]

private def entryChecks (o : Label) : Bool :=
  let v:=center o
  let g:=gauges o
  (List.finRange dim).all fun i => (List.finRange dim).all fun j =>
    decide (jacEntry v g i.val j.val = rowNumber v g (slotOf j) (slotOf i))

private theorem actual_entries (o : Label) : entryChecks o = true := by cases o <;> native_decide

theorem actual_head_derivative (o : Label) (i j : Fin dim) :
    lpOneAlg.toRealSeq (rawJac o (stateAtom (slotOf j))) (slotOf i) = derivativeHead o i j := by
  have all := actual_entries o
  unfold entryChecks at all
  have hi := List.all_eq_true.mp all i (List.mem_finRange _)
  have hij := of_decide_eq_true (List.all_eq_true.mp hi j (List.mem_finRange _))
  have he := raw_entry_number o (slotOf j) (slotOf i)
  rw [←hij] at he
  exact he

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
