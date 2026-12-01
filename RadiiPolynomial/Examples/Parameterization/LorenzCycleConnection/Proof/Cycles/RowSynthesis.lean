import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.CycleObservation

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.RealStructure

import RadiiPolynomial.Analysis.SequenceSpace.Fourier.Realization

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier
open scoped ComplexConjugate
noncomputable section

def character (k : ℤ) (t : ℝ) := Complex.exp ((k:ℂ)*(t:ℂ)*Complex.I)
theorem character_norm (k : ℤ) (t : ℝ) : ‖character k t‖ = 1 := Fourier.norm_exp_mul_I _ _
theorem character_add (k l : ℤ) (t : ℝ) : character (k+l) t = character k t * character l t := by
  simp [character,add_mul,Complex.exp_add]

def waveAtom (t : ℝ) (n : Fin 2) (j : Fin 3) : Slot → ℂ
  | .mode a i k => if n=a ∧ j=i then character k t else 0
  | _ => 0

def dWaveAtom (t : ℝ) (n : Fin 2) (j : Fin 3) : Slot → ℂ
  | .mode a i k => if n=a ∧ j=i then Complex.I*(k:ℂ)*character k t else 0
  | _ => 0

private theorem geom_one (k : ℤ) : 1≤geom k := by unfold geom; exact one_le_pow₀ (by norm_num)
private theorem abs_cast (k : ℤ) : (k.natAbs:ℝ)=|(k:ℝ)| := by
  cases k with
  | ofNat i => simp [Int.natAbs]
  | negSucc i => simp [Int.natAbs];rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) i])];ring
private theorem geom_degree (k : ℤ) : max 1 |(k:ℝ)| ≤ 100*geom k := by
  have hh := one_add_mul_le_pow (a:=(3/100:ℝ)) (by norm_num) k.natAbs
  have hc : (1+(3/100:ℝ))=(103/100:ℝ) := by norm_num
  rw [hc] at hh
  change _ ≤ 100*(103/100:ℝ)^k.natAbs
  apply max_le
  · linarith [geom_one k,show 0≤(103/100:ℝ)^k.natAbs by positivity]
  · rw [←abs_cast k]
    linarith

private theorem wave_cost (t : ℝ) (n : Fin 2) (j : Fin 3) (p : Slot) :
    ‖waveAtom t n j p‖ ≤ 1*FiberTrivialization.weight (E:=WeightedScalar ℂ w) p := by
  rw [WeightedScalar.fiberTrivialization_weight,one_mul]
  cases p with
  | frequency | rate => simp [w,waveAtom]
  | mode a i k =>
    by_cases h:n=a ∧ j=i
    · simpa [waveAtom,w,h,character_norm] using geom_one k
    · simpa [waveAtom,w,h] using (w_pos (.mode a i k)).le

private theorem weak_cost (t : ℝ) (n : Fin 2) (j : Fin 3) (p : Slot) :
    ‖waveAtom t n j p‖ ≤ 100*FiberTrivialization.weight (E:=WeightedScalar ℂ weak) p := by
  rw [WeightedScalar.fiberTrivialization_weight]
  cases p with
  | frequency | rate => norm_num [waveAtom,weak,w,degree]
  | mode a i k =>
    by_cases h:n=a ∧ j=i
    · rw [waveAtom,ite_eq_left h,character_norm,weak,w,degree,←mul_div_assoc]
      exact (le_div_iff₀ (lt_of_lt_of_le (by norm_num) (le_max_left 1 |(k:ℝ)|))).mpr
        (by simpa using geom_degree k)
    · simpa only [waveAtom,ite_eq_right h,norm_zero] using mul_nonneg (by norm_num : (0:ℝ)≤100)
        (PosWeight.weight_pos (w:=weak) (.mode a i k)).le

private theorem deriv_cost (t : ℝ) (n : Fin 2) (j : Fin 3) (p : Slot) :
    ‖dWaveAtom t n j p‖ ≤ 100*FiberTrivialization.weight (E:=WeightedScalar ℂ w) p := by
  rw [WeightedScalar.fiberTrivialization_weight]
  cases p with
  | frequency | rate => norm_num [dWaveAtom,w]
  | mode a i k =>
    by_cases h:n=a ∧ j=i
    · simpa [dWaveAtom,h,w,character_norm] using ((le_max_right 1 |(k:ℝ)|).trans (geom_degree k))
    · simp only [dWaveAtom,ite_eq_right h,norm_zero];exact mul_nonneg (by norm_num) (w_pos _).le

def value (n : Fin 2) (j : Fin 3) (t : ℝ) : State →L[ℂ] ℂ :=
  lpOneAlg.liftCLM (waveAtom t n j) 1 (wave_cost t n j)
def rowValue (n : Fin 2) (j : Fin 3) (t : ℝ) : Rows →L[ℂ] ℂ :=
  lpOneAlg.liftCLM (waveAtom t n j) 100 (weak_cost t n j)
def slope (n : Fin 2) (j : Fin 3) (t : ℝ) : State →L[ℂ] ℂ :=
  lpOneAlg.liftCLM (dWaveAtom t n j) 100 (deriv_cost t n j)

private theorem inject_row (n : Fin 2) (j : Fin 3) : Function.Injective (Slot.mode n j) := by
  intro k l eq
  simpa only [Slot.mode.injEq,true_and] using eq

private theorem read_row {v : Slot → ℝ} [PosWeight v] (x : Weighted v) (n : Fin 2) (j : Fin 3)
    (z : ℤ → ℂ) (f : Slot → ℂ)
    (h : ∀ n' j' k, f (.mode n' j' k) = if n=n' ∧ j=j' then z k else 0)
    (h0 : f .frequency=0) (h1 : f .rate=0) :
    (∑' p, lpOneAlg.toRealSeq x p • f p) = ∑' k, coeffRow x n j k*z k := by
  let g := fun p => lpOneAlg.toRealSeq x p • f p
  have hs : Function.support g ⊆ Set.range (Slot.mode n j) := by
    intro p hp
    change g p ≠ 0 at hp
    cases p with
    | frequency => simp [g,h0] at hp
    | rate => simp [g,h1] at hp
    | mode a i k =>
      by_cases he : n=a ∧ j=i
      · obtain ⟨rfl,rfl⟩:=he;exact ⟨k,rfl⟩
      · simp [g,h,he] at hp
  change (∑' p, g p) = _
  rw [←(inject_row n j).tsum_eq hs]
  simp [g,h,coeffRow,smul_eq_mul]

theorem value_series (n : Fin 2) (j : Fin 3) (t : ℝ) (x : State) :
    value n j t x=Fourier.realization (coeffRow x n j) t := by
  rw [value,lpOneAlg.liftCLM_apply]
  exact read_row x n j (fun k => character k t) _ (fun _ _ _ => rfl) rfl rfl

theorem slope_series (n : Fin 2) (j : Fin 3) (t : ℝ) (x : State) :
    slope n j t x=Fourier.realization (Fourier.derivCoeff (coeffRow x n j)) t := by
  rw [slope,lpOneAlg.liftCLM_apply,read_row x n j (fun k => Complex.I*(k:ℂ)*character k t) _
    (fun _ _ _ => rfl) rfl rfl]
  apply tsum_congr;intro k
  simp only [Fourier.derivCoeff,character];ring

theorem slope_summable (n : Fin 2) (j : Fin 3) (x : State) :
    Summable fun k => ‖Fourier.derivCoeff (coeffRow x n j) k‖ := by
  have h := (lpOneAlg.summable_norm x).comp_injective (inject_row n j)
  apply (h.mul_left 100).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  change ‖Fourier.derivCoeff (coeffRow x n j) k‖ ≤ 100 * ‖x (.mode n j k)‖
  rw [Fourier.norm_derivCoeff,lpOneAlg.norm_eq_abs_toReal_mul_weight x (.mode n j k),WeightedScalar.fiberTrivialization_weight]
  change (k.natAbs:ℝ)*‖coeffRow x n j k‖ ≤ 100*(‖coeffRow x n j k‖*geom k)
  have hk : (k.natAbs:ℝ) ≤ 100*geom k := by
    rw [abs_cast];exact (le_max_right _ _).trans (geom_degree k)
  nlinarith [mul_le_mul_of_nonneg_right hk (norm_nonneg (coeffRow x n j k))]

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
