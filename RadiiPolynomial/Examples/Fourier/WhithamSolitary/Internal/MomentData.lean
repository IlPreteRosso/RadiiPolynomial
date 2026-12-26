import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.FiniteProducts

/-! Certified signed moment of the twice-lifted periodic center. -/

noncomputable section
open LeanCert.Core

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

/-- Raw cosine synthesis amplitude of the twice-lifted center. -/
def twiceAmplitude (p : WaveData) (i : Fin (p.order+1)) : ℝ :=
  (WaveData.cosineMultiplicity i.val : ℝ) * (p.projected i : ℝ) * (liftMode p i.val)^2

def twiceBox (p : WaveData) (i : Fin (p.order+1)) : IntervalDyadic :=
  let L := liftModeBox p i.val
  mulBox (mulBox (point (WaveData.cosineMultiplicity i.val)) (point (p.projected i))) (mulBox L L)

theorem mem_twiceBox (p : WaveData) (i : Fin (p.order+1)) : twiceAmplitude p i ∈ twiceBox p i := by
  unfold twiceAmplitude twiceBox
  rw [pow_two]
  exact mem_mulBox (mem_mulBox (mem_point _) (mem_point _))
    (mem_mulBox (mem_liftModeBox _ _) (mem_liftModeBox _ _))

/-- Integral weight with the factor \(1-e^{-4ad}\) removed. -/
def momentWeight (p : WaveData) (a : ℚ) (i : ℕ) : ℝ :=
  ((-1 : ℝ)^i) * (2*(a : ℝ)) / ((2*(a : ℝ))^2+(cellFrequency p.halfWidth i)^2)

def momentDenominator (p : WaveData) (a : ℚ) (i : ℕ) : IntervalDyadic :=
  let b := point (2*a)
  let q := freqBox p.halfWidth i
  (mulBox b b).add (mulBox q q)

def momentWeightBox (p : WaveData) (a : ℚ) (i : ℕ) : IntervalDyadic :=
  divideBox (point (((-1 : ℚ)^i)*(2*a))) (momentDenominator p a i)

def MomentDomains (p : WaveData) (a : ℚ) : Prop :=
  ∀ i : Fin (2*p.order+1), 0 < (momentDenominator p a i.val).lo.toRat

theorem mem_momentWeightBox (p : WaveData) (a : ℚ) (i : ℕ)
    (h : 0 < (momentDenominator p a i).lo.toRat) :
    momentWeight p a i ∈ momentWeightBox p a i := by
  apply mem_divideBox ?_ ?_ h
  · have hN := mem_point (((-1 : ℚ)^i)*(2*a))
    push_cast at hN
    exact hN
  · rw [pow_two, pow_two]
    have hb : (2*(a : ℝ)) ∈ point (2*a) := by
      simpa only [Rat.cast_mul, Rat.cast_ofNat] using mem_point (2*a)
    exact IntervalDyadic.mem_add (mem_mulBox hb hb) (mem_mulBox (mem_freqBox _ _) (mem_freqBox _ _))

def momentInnerIndex {n : ℕ} (i j : Fin (n+1)) : Fin (2*n+1) :=
  ⟨i.val+j.val, by have hi:=i.isLt; have hj:=j.isLt; omega⟩

def momentDiffIndex {n : ℕ} (i j : Fin (n+1)) : Fin (2*n+1) :=
  ⟨((i.val : ℤ)-(j.val : ℤ)).natAbs, by have hi:=i.isLt; have hj:=j.isLt; omega⟩

/-- Signed weighted energy. Both positive/negative mode copies are encoded
by the product-of-cosines rule. -/
def liftedMoment (p : WaveData) (a : ℚ) : ℝ :=
  ∑ i : Fin (p.order+1), ∑ j : Fin (p.order+1),
    twiceAmplitude p i * twiceAmplitude p j *
      ((momentWeight p a (i.val+j.val) +
        momentWeight p a (((i.val : ℤ)-(j.val : ℤ)).natAbs))/2)

def liftedMomentBox (p : WaveData) (a : ℚ) : IntervalDyadic :=
  let B : Array IntervalDyadic := Array.ofFn (twiceBox p)
  let W : Array IntervalDyadic := Array.ofFn (fun i : Fin (2*p.order+1) => momentWeightBox p a i.val)
  sumBox (List.ofFn fun i : Fin (p.order+1) =>
    sumBox (List.ofFn fun j : Fin (p.order+1) =>
      mulBox (mulBox (B[i.val]'(by simp [B,i.isLt])) (B[j.val]'(by simp [B,j.isLt])))
        (mulBox ((W[(momentInnerIndex i j).val]'(by simpa [W] using (momentInnerIndex i j).isLt)).add
          (W[(momentDiffIndex i j).val]'(by simpa [W] using (momentDiffIndex i j).isLt)))
          (point (1/2)))))

theorem mem_liftedMomentBox (p : WaveData) (a : ℚ) (h : MomentDomains p a) :
    liftedMoment p a ∈ liftedMomentBox p a := by
  apply sumBox_fin_mem
  intro i
  apply sumBox_fin_mem
  intro j
  simp only [Array.getElem_ofFn]
  apply mem_mulBox (mem_mulBox (mem_twiceBox p i) (mem_twiceBox p j))
  rw [div_eq_mul_inv]
  apply mem_mulBox (y := (2 : ℝ)⁻¹)
  · exact IntervalDyadic.mem_add (mem_momentWeightBox _ _ _ (h (momentInnerIndex i j)))
      (mem_momentWeightBox _ _ _ (h (momentDiffIndex i j)))
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_inv,one_div,one_mul] using mem_point (1/2)

theorem liftedMoment_upper (p : WaveData) (a : ℚ) (h : MomentDomains p a)
    {Q : ℚ} (hc : (liftedMomentBox p a).hi.toRat ≤ Q) :
    liftedMoment p a ≤ (Q : ℝ) :=
  (mem_liftedMomentBox p a h).2.trans ((Rat.cast_le (K:=ℝ)).2 hc)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
