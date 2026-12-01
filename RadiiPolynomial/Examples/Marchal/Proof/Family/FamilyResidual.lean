import RadiiPolynomial.Examples.Marchal.Proof.Family.ContinuationTail
import RadiiPolynomial.Examples.Marchal.Proof.Lagrange.EndpointData
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.PartialEvaluation

/-! Coefficient algebra and bounded polynomial lower-order part of (28).
The index pair stores time mode first and parameter mode second.
Components 0–2 are a, β, α, then u, v and w in that order.
The graph derivative is in the residual row order g, f, h. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual

open RadiiPolynomial RadiiPolynomial.Examples.Marchal RadiiPolynomial.lpOneAlg
open RadiiPolynomial.Examples.Marchal.Internal.ContinuationTail
open Complex (I)
open scoped Matrix

noncomputable section

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by change (1 : ℝ) ≤ 11 / 10; norm_num⟩

abbrev timeWeight : ℤ → ℝ := fun k => (sourceWeight : ℝ) ^ k.natAbs
abbrev parameterWeight : ℤ → ℝ := unitWeight
abbrev Family := l1Product ℂ timeWeight parameterWeight
abbrev Parameters := lpOneAlg ℤ (WeightedScalar ℂ parameterWeight)
abbrev State := Fin 10 → Family

/-- Parameter Ω is (1-s)/2 in the exported convention. -/
def omega : Family :=
  (1 / 2 : ℂ) • (1 : Family) -
    (1 / 4 : ℂ) • ((single (0, 1) 1 : Family) + (single (0, -1) 1 : Family))

def timeShift (θ : ℝ) : Family →L[ℂ] Family :=
  diagCLM (fun p => phase θ p.1) 1 (fun p => (phase_norm θ p.1).le)

def timeReflect : Family →A[ℂ] Family :=
  autMap (AddEquiv.prodCongr (AddEquiv.neg ℤ) (AddEquiv.refl ℤ))
    (fun p => by
      rw [WeightedScalar.fiberTrivialization_weight, WeightedScalar.fiberTrivialization_weight]
      change timeWeight (-p.1) * parameterWeight p.2 ≤ timeWeight p.1 * parameterWeight p.2
      simp only [timeWeight, Int.natAbs_neg, le_refl])

def timeMean : Family →L[ℂ] Family :=
  diagCLM (fun p => if p.1 = 0 then 1 else 0) 1 (by
    intro p
    split_ifs <;> simp)

def timeZero : Family →A[ℂ] Parameters :=
  liftAlgHom (fun p : ℤ × ℤ => (single p.2 (1 : ℂ) : Parameters)) 1
    (fun p => by
      rw [norm_single, norm_one, one_mul, WeightedScalar.fiberTrivialization_weight]
      rw [WeightedScalar.fiberTrivialization_weight]
      change 1 ≤ 1 * (timeWeight p.1 * 1)
      simpa only [one_mul, mul_one] using one_le_pow₀
        (Fact.out : (1 : ℝ) ≤ (sourceWeight : ℝ)) (n := p.1.natAbs))
    (by rw [Prod.snd_zero, one_eq_single_zero])
    (fun p q => by rw [Prod.snd_add, single_mul_single, one_mul])

def atTimeZero (f : Family) : Family :=
  embSnd timeWeight parameterWeight (timeZero f)

def delta (j : ℝ) (f : Family) : Family := f - timeShift (j * angle) f

/-- The bounded terms of the ten residual rows, retaining the three anchor rows. -/
def lowerOrder (x : State) : State :=
  let a := x 0
  let w := x 9
  let W := w ^ 3
  let RW := timeReflect W
  let d (i : Fin 10) := delta 1 (x i)
  let gravity (i : Fin 10) := W * d i + RW * delta 2 (x i)
  ![atTimeZero (x 5) - 1,
    timeMean (x 3),
    atTimeZero (w ^ 2 * ((d 3)^2 + (d 4)^2 + a * (d 5)^2)) - 1,
    x 1 - omega^2 * x 3 + 2 * omega * x 7 + gravity 3,
    -(omega^2 * x 4) - 2 * omega * x 6 + gravity 4,
    gravity 5,
    -x 6,
    -x 7,
    -x 8,
    x 2 + W * (d 3 * d 6 + d 4 * d 7 + a * d 5 * d 8)]

def timeDeriv (f : Family) (p : ℤ × ℤ) : ℂ := I * (p.1 : ℂ) * toRealSeq f p

/-- The derivative's residual slots are (v', u', w'). -/
def derivativeRows (x : State) : Fin 10 → (ℤ × ℤ → ℂ) :=
  ![0, 0, 0, timeDeriv (x 6), timeDeriv (x 7), timeDeriv (x 8),
    timeDeriv (x 3), timeDeriv (x 4), timeDeriv (x 5), timeDeriv (x 9)]

def rawResidual (x : State) (i : Fin 10) (p : ℤ × ℤ) : ℂ :=
  derivativeRows x i p + toRealSeq (lowerOrder x i) p

/-- Invert the leading time derivative after reordering the g and f triples.
The output rows are the u, v and w tails in the original state order. -/
def tailReorder {α : Type*} [Zero α] (r : Fin 10 → α) : Fin 10 → α :=
  ![0, 0, 0, r 6, r 7, r 8, r 3, r 4, r 5, r 9]

def tailReturn (r : Fin 10 → (ℤ × ℤ → ℂ)) (i : Fin 10) (p : ℤ × ℤ) : ℂ :=
  tailSymbol p.1 * tailReorder r i p

theorem timeTail_after_deriv (f : Family) (p : ℤ × ℤ) :
    tailSymbol p.1 * timeDeriv f p = if 70 < p.1.natAbs then toRealSeq f p else 0 := by
  unfold timeDeriv tailSymbol
  split_ifs with hk
  · have hne : (I * (p.1 : ℂ)) ≠ 0 := by
      apply mul_ne_zero Complex.I_ne_zero
      exact_mod_cast (show p.1 ≠ 0 by intro he; simp [he] at hk)
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  · rw [zero_mul]

/-- The corrected raw tail composite is bounded: the derivative cancels
exactly on each evolving state slot, and the remaining rows are the
bounded diagonal applied to lower-order polynomial data. -/
theorem tailReturn_raw_solves (x : State) (i : Fin 10) (p : ℤ × ℤ) :
    tailReturn (rawResidual x) i p =
      (if 3 ≤ i.val ∧ 70 < p.1.natAbs then toRealSeq (x i) p else 0) +
      tailReturn (fun j => toRealSeq (lowerOrder x j)) i p := by
  fin_cases i <;>
    simp [tailReturn, tailReorder, rawResidual, derivativeRows, Fin.isValue, mul_add, timeTail_after_deriv]

def highProject : Family →L[ℂ] Family :=
  diagCLM (fun p => if 70 < p.1.natAbs then 1 else 0) 1 (by
    intro p
    split_ifs <;> simp)

def tailDiag : Family →L[ℂ] Family :=
  diagCLM (fun p => tailSymbol p.1) (1 / 71) (fun p => tailSymbol_bound p.1)

theorem tailDiag_norm : ‖tailDiag‖ ≤ 1 / 71 :=
  norm_diagCLM_le _ _ _ (by norm_num)

def tailFamily (x : State) (i : Fin 10) : Family :=
  (if 3 ≤ i.val then highProject (x i) else 0) + tailDiag (tailReorder (lowerOrder x) i)

theorem tailFamily_coeff (x : State) (i : Fin 10) (p : ℤ × ℤ) :
    toRealSeq (tailFamily x i) p = tailReturn (rawResidual x) i p := by
  rw [tailReturn_raw_solves]
  fin_cases i <;>
    simp [tailFamily, tailReturn, tailReorder, highProject, tailDiag, toRealSeq_add,
      toRealSeq_diagCLM, toRealSeq_zero, Fin.isValue]

private theorem map_tailReorder {α β : Type*} [Zero α] [Zero β] (g : α → β)
    (hg : g 0 = 0) (x : Fin 10 → α) (i : Fin 10) :
    g (tailReorder x i) = tailReorder (fun j => g (x j)) i := by
  fin_cases i <;> simp [tailReorder, hg, Fin.isValue]

private theorem tailReorder_derivativeRows (x : State) (i : Fin 10)
    (hi : 3 ≤ i.val) :
    tailReorder (derivativeRows x) i = timeDeriv (x i) := by
  fin_cases i <;> norm_num [Fin.isValue] at hi
  all_goals rfl

/-- Once all raw rows vanish, every evolving derivative lies in the same
weighted product carrier. -/
theorem derivative_mem_of_raw_zero (x : State) (hx : ∀ i p, rawResidual x i p = 0)
    (i : Fin 10) (hi : 3 ≤ i.val) :
    ∃ d : Family, toRealSeq d = timeDeriv (x i) := by
  let d : State := fun j => -lowerOrder x j
  have hd : (fun j => toRealSeq (d j)) = derivativeRows x := by
    funext j p
    rw [show d j = -lowerOrder x j from rfl, toRealSeq_neg]
    exact (eq_neg_of_add_eq_zero_left (hx j p)).symm
  refine ⟨tailReorder d i, ?_⟩
  rw [map_tailReorder toRealSeq toRealSeq_zero, hd, tailReorder_derivativeRows x i hi]

/-- Evaluate the even parameter index at θ = arccos(1−2Ω). -/
def partialEval (θ : ℝ) : Family →L[ℂ] FourierL1 sourceWeight :=
  evalSnd timeWeight parameterWeight (phase θ) (fun n => (phase_norm θ n).le)

theorem partialEval_atom (θ : ℝ) (k n : ℤ) :
    partialEval θ (single (k, n) 1) = single k (phase θ n) :=
  evalSnd_single _ _ _ _ _ _

theorem norm_partialEval_le (θ : ℝ) : ‖partialEval θ‖ ≤ 1 :=
  norm_evalSnd_le timeWeight parameterWeight (phase θ) (fun n => (phase_norm θ n).le)

def insertConstant : FourierL1 sourceWeight →L[ℂ] Family :=
  (embFst (𝕜 := ℂ) timeWeight parameterWeight).toContinuousLinearMap

theorem norm_insertConstant (x : FourierL1 sourceWeight) : ‖insertConstant x‖ = ‖x‖ :=
  norm_embFst_of_weight_zero _ _ rfl x

theorem partialEval_insertConstant (θ : ℝ) :
    (partialEval θ).comp insertConstant = ContinuousLinearMap.id ℂ _ := by
  apply continuousLinearMap_ext
  intro k
  change partialEval θ (embFst timeWeight parameterWeight (single k 1)) = single k 1
  rw [embFst_single, partialEval_atom]
  simp [phase]

theorem partialEval_tail (θ : ℝ) :
    (partialEval θ).comp tailDiag = (tailInverse sourceWeight).comp (partialEval θ) :=
  comp_fstDiag_eq_of_evalSnd_single (phase θ) (partialEval θ) (partialEval_atom θ)
    tailSymbol (1 / 71) tailSymbol_bound

end
end RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
