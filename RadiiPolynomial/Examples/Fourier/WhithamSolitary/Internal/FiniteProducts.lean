import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.FiniteSymbols
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CellRows

/-! Residual products on the two actually archived cosine tables. -/

noncomputable section
open LeanCert.Core

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

private theorem zero_in_box : (0 : ℝ) ∈ point 0 := by exact_mod_cast mem_point 0
private theorem one_in_box : (1 : ℝ) ∈ point 1 := by exact_mod_cast mem_point 1

def sumBox (v : List IntervalDyadic) : IntervalDyadic := v.foldr IntervalDyadic.add (point 0)

private theorem sumBox_list_mem {X : List ℝ} {v : List IntervalDyadic}
    (h : List.Forall₂ (fun x I => x ∈ I) X v) : X.sum ∈ sumBox v := by
  induction h with
  | nil => exact zero_in_box
  | cons h₀ _ ih => exact IntervalDyadic.mem_add h₀ ih

theorem sumBox_fin_mem {n : ℕ} {x : Fin n → ℝ} {v : Fin n → IntervalDyadic}
    (h : ∀ i, x i ∈ v i) :
    (∑ i, x i) ∈ sumBox (List.ofFn v) := by
  rw [← List.sum_ofFn]
  induction n with
  | zero => exact zero_in_box
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.sum_cons]
    exact IntervalDyadic.mem_add (h 0) (ih (fun j => h j.succ))

def centerBoxes (p : WaveData) : Array IntervalDyadic :=
  (List.ofFn (fun i : Fin (p.order+1) => point (p.projected i))).toArray

def coeffBox (_p : WaveData) (B : Array IntervalDyadic) (i : ℕ) : IntervalDyadic :=
  B[i]?.getD (point 0)

theorem mem_coeffBox (p : WaveData) (i : ℕ) :
    storedCenter p i ∈ coeffBox p (centerBoxes p) i := by
  unfold storedCenter coeffBox centerBoxes
  by_cases h : i < p.order+1
  · rw [dite_eq_left h]
    simpa only [List.getElem?_toArray, List.getElem?_ofFn, h, Option.getD_some, dite_eq_left]
      using mem_point (p.projected ⟨i,h⟩)
  · rw [dite_eq_right h]
    simpa [List.getElem?_toArray, List.getElem?_ofFn, h] using zero_in_box

/-- Cosine storage has the second convolution summand only for a positive
input column. -/
def squareRow (p : WaveData) (i : ℕ) : ℝ :=
  ∑ j : Fin (p.order+1), storedCenter p j.val *
    (storedCenter p (Int.natAbs ((i : ℤ)-j.val)) +
      if j.val = 0 then 0 else storedCenter p (i+j.val))

def squareRowBox (p : WaveData) (B : Array IntervalDyadic) (i : ℕ) : IntervalDyadic :=
  sumBox (List.ofFn (fun j : Fin (p.order+1) =>
    mulBox (coeffBox p B j.val) ((coeffBox p B (Int.natAbs ((i : ℤ)-j.val))).add
      (if j.val = 0 then point 0 else coeffBox p B (i+j.val)))))

theorem mem_squareRowBox (p : WaveData) (i : ℕ) :
    squareRow p i ∈ squareRowBox p (centerBoxes p) i := by
  apply sumBox_fin_mem
  intro j
  apply mem_mulBox (mem_coeffBox p j.val)
  apply IntervalDyadic.mem_add (mem_coeffBox p _)
  by_cases h : j.val = 0
  · simpa only [h, ↓reduceIte] using zero_in_box
  · simpa only [ite_eq_right h] using mem_coeffBox p (i+j.val)

def liftMode (p : WaveData) (i : ℕ) : ℝ :=
  if p.surfaceTension = 0 then 1+4*((i : ℝ)/p.halfWidth)^2
  else 1+(p.surfaceTension : ℝ)*(cellFrequency p.halfWidth i)^2

def liftModeBox (p : WaveData) (i : ℕ) : IntervalDyadic :=
  if p.surfaceTension = 0 then point (1+4*((i : ℚ)/p.halfWidth)^2)
  else
    let q := freqBox p.halfWidth i
    (point 1).add (mulBox (point p.surfaceTension) (mulBox q q))

theorem mem_liftModeBox (p : WaveData) (i : ℕ) : liftMode p i ∈ liftModeBox p i := by
  unfold liftMode liftModeBox
  by_cases h : p.surfaceTension = 0
  · simp only [h, ↓reduceIte]
    have hp := mem_point (1+4*((i : ℚ)/p.halfWidth)^2)
    push_cast at hp
    exact hp
  · simp only [ite_eq_right h, pow_two]
    exact IntervalDyadic.mem_add one_in_box (mem_mulBox (mem_point p.surfaceTension)
      (mem_mulBox (mem_freqBox _ _) (mem_freqBox _ _)))

def linearRow (p : WaveData) (i : ℕ) : ℝ :=
  (whithamSymbol p.surfaceTension (cellFrequency p.halfWidth i)-(p.speed : ℝ)) *
    storedCenter p i

def finiteResidual (p : WaveData) (i : ℕ) : ℝ :=
  liftMode p i * (linearRow p i+squareRow p i)

def linearRowBox (p : WaveData) (B : Array IntervalDyadic) (i : ℕ) : IntervalDyadic :=
  if i < p.order+1 then
    mulBox ((dispersionBox p.surfaceTension p.halfWidth i).sub (point p.speed)) (coeffBox p B i)
  else point 0

def finiteResidualBox (p : WaveData) (B : Array IntervalDyadic) (i : ℕ) : IntervalDyadic :=
  mulBox (liftModeBox p i) ((linearRowBox p B i).add (squareRowBox p B i))

def SymbolDomains (p : WaveData) : Prop :=
  ∀ i : Fin (p.order+1), i.val ≠ 0 → (0 < (freqBox p.halfWidth i.val).lo.toRat ∧
    0 < (tanhDenominator (freqBox p.halfWidth i.val)).lo.toRat)

theorem mem_finiteResidualBox (p : WaveData) (hd : 0 < p.halfWidth) (h : SymbolDomains p)
    (i : ℕ) : finiteResidual p i ∈ finiteResidualBox p (centerBoxes p) i := by
  apply mem_mulBox (mem_liftModeBox p i)
  refine IntervalDyadic.mem_add ?_ (mem_squareRowBox p i)
  unfold linearRowBox
  by_cases hi : i < p.order+1
  · rw [ite_eq_left hi]
    have hdom := h ⟨i,hi⟩
    exact mem_mulBox (IntervalDyadic.mem_sub
      (mem_dispersionBox _ hd (fun hz => (hdom hz).1) (fun hz => (hdom hz).2)) (mem_point p.speed))
      (mem_coeffBox p i)
  · unfold linearRow storedCenter
    rw [ite_eq_right hi, dite_eq_right hi, mul_zero]
    exact zero_in_box

def boxMagnitude (I : IntervalDyadic) : ℚ := max |I.lo.toRat| |I.hi.toRat|

theorem abs_of_mem_box_le {x : ℝ} {I : IntervalDyadic} (h : x ∈ I) :
    |x| ≤ (boxMagnitude I : ℝ) := by
  have hm : |x| ≤ max |(I.lo.toRat : ℝ)| |(I.hi.toRat : ℝ)| := by
    refine abs_le.2 ⟨?_,?_⟩
    · have hl : -max |(I.lo.toRat : ℝ)| |(I.hi.toRat : ℝ)| ≤ -|(I.lo.toRat : ℝ)| :=
        neg_le_neg (le_max_left _ _)
      exact hl.trans ((neg_abs_le _).trans h.1)
    · exact h.2.trans ((le_abs_self _).trans (le_max_right _ _))
  simpa [boxMagnitude, Rat.cast_max, Rat.cast_abs] using hm

def finiteResidualMassSq (p : WaveData) : ℚ :=
  let B := centerBoxes p
  ∑ i : Fin (2*p.order+1), WaveData.cosineMultiplicity i.val *
    (boxMagnitude (finiteResidualBox p B i.val))^2

theorem finiteResidual_mass_bound (p : WaveData) (hd : 0 < p.halfWidth) (h : SymbolDomains p) :
    (∑ i : Fin (2*p.order+1), (WaveData.cosineMultiplicity i.val : ℝ) *
      (finiteResidual p i.val)^2) ≤ (finiteResidualMassSq p : ℝ) := by
  unfold finiteResidualMassSq
  push_cast
  apply Finset.sum_le_sum
  intro i _
  have h₀ := pow_le_pow_left₀ (abs_nonneg (finiteResidual p i.val))
    (abs_of_mem_box_le (mem_finiteResidualBox p hd h i.val)) 2
  rw [sq_abs] at h₀
  exact mul_le_mul_of_nonneg_left h₀ (by
    unfold WaveData.cosineMultiplicity
    split_ifs <;> positivity)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
