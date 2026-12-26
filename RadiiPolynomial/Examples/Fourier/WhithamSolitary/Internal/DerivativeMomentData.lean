import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.MomentData

/-! Signed exponential moments of the three actual center coefficients. -/

noncomputable section
open LeanCert.Core

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

inductive CenterTerm | zero | first | second
  deriving DecidableEq, Repr

def centerTermFactor (k : CenterTerm) (p : WaveData) (i : ℕ) : ℝ :=
  match k with
  | .zero => 2*(liftMode p i-1)
  | .first => if p.surfaceTension=0 then 16*((i : ℝ)/p.halfWidth)/Real.pi
      else 4*(p.surfaceTension:ℝ)*cellFrequency p.halfWidth i
  | .second => 2

def centerTermFactorBox (k : CenterTerm) (p : WaveData) (i : ℕ) : IntervalDyadic :=
  match k with
  | .zero => mulBox (point 2) ((liftModeBox p i).sub (point 1))
  | .first => if p.surfaceTension=0 then divideBox (point (16*((i : ℚ)/p.halfWidth))) piBox
      else mulBox (point (4*p.surfaceTension)) (freqBox p.halfWidth i)
  | .second => point 2

private theorem piBox_positive : 0 < piBox.lo.toRat := by native_decide

theorem mem_centerTermFactorBox (k : CenterTerm) (p : WaveData) (i : ℕ) :
    centerTermFactor k p i ∈ centerTermFactorBox k p i := by
  have h1 : (1 : ℝ) ∈ point 1 := by exact_mod_cast mem_point 1
  have h2 : (2 : ℝ) ∈ point 2 := by exact_mod_cast mem_point 2
  cases k
  · exact mem_mulBox h2 (IntervalDyadic.mem_sub (mem_liftModeBox p i) h1)
  · unfold centerTermFactor centerTermFactorBox
    by_cases h : p.surfaceTension=0
    · rw [ite_eq_left h,ite_eq_left h]
      have hi := mem_point (16*((i : ℚ)/p.halfWidth))
      push_cast at hi
      exact mem_divideBox hi mem_piBox piBox_positive
    · rw [ite_eq_right h,ite_eq_right h]
      have hp := mem_point (4*p.surfaceTension)
      push_cast at hp
      exact mem_mulBox hp (mem_freqBox _ _)
  · exact h2

def termAmplitude (k : CenterTerm) (p : WaveData) (i : Fin (p.order+1)) : ℝ :=
  (WaveData.cosineMultiplicity i.val : ℝ)*(p.projected i : ℝ)*centerTermFactor k p i.val

def termAmplitudeBox (k : CenterTerm) (p : WaveData) (i : Fin (p.order+1)) : IntervalDyadic :=
  mulBox (mulBox (point (WaveData.cosineMultiplicity i.val)) (point (p.projected i)))
    (centerTermFactorBox k p i.val)

theorem mem_termAmplitudeBox (k : CenterTerm) (p : WaveData) (i : Fin (p.order+1)) :
    termAmplitude k p i ∈ termAmplitudeBox k p i :=
  mem_mulBox (mem_mulBox (mem_point _) (mem_point _)) (mem_centerTermFactorBox _ _ _)

def termAmplitudeMass (k : CenterTerm) (p : WaveData) : ℚ :=
  ∑ i : Fin (p.order+1), boxMagnitude (termAmplitudeBox k p i)

theorem termAmplitude_mass_le (k : CenterTerm) (p : WaveData) :
    (∑ i : Fin (p.order+1), |termAmplitude k p i|) ≤ (termAmplitudeMass k p : ℝ) := by
  unfold termAmplitudeMass
  push_cast
  exact Finset.sum_le_sum (fun i _ => abs_of_mem_box_le (mem_termAmplitudeBox k p i))

def paritySign : CenterTerm → ℚ
  | .first => -1
  | _ => 1

def signedTermMoment (k : CenterTerm) (p : WaveData) (a : ℚ) : ℝ :=
  ∑ i : Fin (p.order+1), ∑ j : Fin (p.order+1),
    termAmplitude k p i * termAmplitude k p j *
      ((momentWeight p a (((i.val : ℤ)-(j.val : ℤ)).natAbs) +
        (paritySign k:ℝ)*momentWeight p a (i.val+j.val))/2)

def signedTermMomentBox (k : CenterTerm) (p : WaveData) (a : ℚ) : IntervalDyadic :=
  let B : Array IntervalDyadic := Array.ofFn (termAmplitudeBox k p)
  let W : Array IntervalDyadic := Array.ofFn (fun i : Fin (2*p.order+1) => momentWeightBox p a i.val)
  let S := point (paritySign k)
  sumBox (List.ofFn fun i : Fin (p.order+1) =>
    sumBox (List.ofFn fun j : Fin (p.order+1) =>
      mulBox (mulBox (B[i.val]'(by simp [B,i.isLt])) (B[j.val]'(by simp [B,j.isLt])))
        (mulBox ((W[(momentDiffIndex i j).val]'(by simpa [W] using (momentDiffIndex i j).isLt)).add
          (mulBox S (W[(momentInnerIndex i j).val]'(by simpa [W] using (momentInnerIndex i j).isLt))))
          (point (1/2)))))

theorem mem_signedTermMomentBox (k : CenterTerm) (p : WaveData) (a : ℚ) (h : MomentDomains p a) :
    signedTermMoment k p a ∈ signedTermMomentBox k p a := by
  apply sumBox_fin_mem
  intro i
  apply sumBox_fin_mem
  intro j
  simp only [Array.getElem_ofFn]
  apply mem_mulBox (mem_mulBox (mem_termAmplitudeBox k p i) (mem_termAmplitudeBox k p j))
  rw [div_eq_mul_inv]
  apply mem_mulBox (y := (2 : ℝ)⁻¹)
  · exact IntervalDyadic.mem_add (mem_momentWeightBox _ _ _ (h (momentDiffIndex i j)))
      (mem_mulBox (mem_point _) (mem_momentWeightBox _ _ _ (h (momentInnerIndex i j))))
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_inv,one_div,one_mul] using mem_point (1/2)

theorem signedTermMoment_le (k : CenterTerm) (p : WaveData) (a : ℚ) (h : MomentDomains p a)
    {M : ℚ} (hM : (signedTermMomentBox k p a).hi.toRat ≤ M) :
    signedTermMoment k p a ≤ (M : ℝ) :=
  (mem_signedTermMomentBox k p a h).2.trans ((Rat.cast_le (K:=ℝ)).2 hM)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
