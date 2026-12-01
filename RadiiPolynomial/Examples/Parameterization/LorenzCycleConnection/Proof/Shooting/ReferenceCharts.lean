import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.MatchingData

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.ExactInterval

import LeanCert.Core.IntervalRat.Taylor

import Mathlib.Data.Rat.Floor

import LeanCert.Engine.Eval.Core

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The Fourier boundary charts at the transverse coordinates used by
the archived matching problem. The true invariant traces are separate. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open LeanCert.Core
open Finset

abbrev Boundary := Fin 2
abbrev Mode := Fin 71

private def readPair (s : String) : ℤ × ℤ :=
  match s.splitOn " " with
  | [a,b] => (a.toInt?.getD 0,b.toInt?.getD 0)
  | _ => (0,0)

private def chartRows : Array (ℤ × ℤ) :=
  (((include_str "data"/"charts.txt").splitOn "\n").filter (· ≠ "")).toArray.map readPair

private def chartEntry (side : Boundary) (k : Mode) (i : Fin 3) : ℤ×ℤ :=
  chartRows[(71*side.val+k.val)*3+i.val]!

def realAmplitude (side : Boundary) (k : Mode) (i : Fin 3) : ℚ :=
  ((chartEntry side k i).1:ℚ)/2^48

def imagAmplitude (side : Boundary) (k : Mode) (i : Fin 3) : ℚ :=
  ((chartEntry side k i).2:ℚ)/2^48

def countMode (k : Mode) : ℚ := if k.val=0 then 1 else 2

def periodQ (side : Boundary) : ℚ :=
  if side.val=0 then 1558652210716175/10^15 else 23059072639398477/10^16

def scaleQ (side : Boundary) (k : Mode) : ℚ := 2*(k.val:ℚ) / periodQ side

def frequency (side : Boundary) (k : Mode) : ℝ := (scaleQ side k:ℝ)*Real.pi

def finiteTrace (side : Boundary) (t : ℝ) : Spatial :=
  fun i => ∑ k : Mode, (countMode k:ℝ) *
    ((realAmplitude side k i:ℝ)*Real.cos (frequency side k*t) -
     (imagAmplitude side k i:ℝ)*Real.sin (frequency side k*t))

def finiteTracePrime (side : Boundary) (t : ℝ) : Spatial :=
  fun i => ∑ k : Mode, (countMode k:ℝ) * (frequency side k *
    (-(realAmplitude side k i:ℝ)*Real.sin (frequency side k*t) -
      (imagAmplitude side k i:ℝ)*Real.cos (frequency side k*t)))

def phaseIndex (side : Boundary) : Index := if side.val=0 then unstablePhase else stablePhase
def phaseCenterQ (side : Boundary) : ℚ := physicalCenterQ (phaseIndex side)

def phaseBox (side : Boundary) (wide : Bool) : QInterval :=
  if wide then QInterval.around (phaseCenterQ side) (1/10000000)
  else QInterval.point (phaseCenterQ side)

def piBox : QInterval := ⟨314159265358979323846/10^20,314159265358979323847/10^20⟩

theorem piBox_contains : piBox.Contains Real.pi := by
  constructor
  · have h := Real.pi_gt_d20
    norm_num [piBox] at *
    exact h.le
  · have h := Real.pi_lt_d20
    norm_num [piBox] at *
    exact h.le

def frequencyBox (side : Boundary) (k : Mode) : QInterval :=
  QInterval.mul (QInterval.point (scaleQ side k)) piBox

private def toCert (I : QInterval) : IntervalRat :=
  ⟨min I.lo I.hi,max I.lo I.hi,min_le_max⟩

private def ofCert (I : IntervalRat) : QInterval := ⟨I.lo,I.hi⟩

private theorem mem_toCert {I : QInterval} {x : ℝ} (hx : I.Contains x) : x ∈ toCert I := by
  rw [IntervalRat.mem_def]
  simp only [toCert,Rat.cast_min,Rat.cast_max]
  exact ⟨(min_le_left _ _).trans hx.1,hx.2.trans (le_max_right _ _)⟩

private def sinBox (I : QInterval) : QInterval :=
  ofCert (IntervalRat.sinComputable (toCert I) 52)

private def cosBox (I : QInterval) : QInterval :=
  ofCert (IntervalRat.cosComputable (toCert I) 52)

private theorem sinBox_contains {I : QInterval} {x : ℝ} (hx : I.Contains x) :
    (sinBox I).Contains (Real.sin x) := by
  have h := IntervalRat.mem_sinComputable (mem_toCert hx) 52
  rw [IntervalRat.mem_def] at h
  exact h

private theorem cosBox_contains {I : QInterval} {x : ℝ} (hx : I.Contains x) :
    (cosBox I).Contains (Real.cos x) := by
  have h := IntervalRat.mem_cosComputable (mem_toCert hx) 52
  rw [IntervalRat.mem_def] at h
  exact h

def turns (side : Boundary) (k : Mode) : ℤ :=
  ⌊scaleQ side k * phaseCenterQ side / 2 + 1/2⌋

def reducedBox (side : Boundary) (k : Mode) (T : QInterval) : QInterval :=
  QInterval.sub (QInterval.mul (frequencyBox side k) T)
    (QInterval.mul (QInterval.point (2*(turns side k:ℚ))) piBox)

private theorem reducedBox_contains (side : Boundary) (k : Mode) {T : QInterval} {t : ℝ}
    (h : T.Contains t) :
    (reducedBox side k T).Contains (frequency side k*t-2*Real.pi*(turns side k:ℝ)) := by
  have hω := QInterval.mul_contains (QInterval.point_contains (scaleQ side k)) piBox_contains
  have he := QInterval.sub_contains (QInterval.mul_contains hω h)
    (QInterval.mul_contains (QInterval.point_contains (2*(turns side k:ℚ))) piBox_contains)
  have hshift : (((2*(turns side k:ℚ)):ℚ):ℝ)*Real.pi = 2*Real.pi*(turns side k:ℝ) := by
    push_cast
    ring
  rw [hshift] at he
  exact he

private theorem local_sinBox (side : Boundary) (k : Mode) {T : QInterval} {t : ℝ}
    (h : T.Contains t) : (sinBox (reducedBox side k T)).Contains (Real.sin (frequency side k*t)) := by
  have he := Real.sin_add_int_mul_two_pi (frequency side k*t) (-(turns side k))
  have hc := sinBox_contains (reducedBox_contains side k h)
  have hm : frequency side k*t-2*Real.pi*(turns side k:ℝ) =
      frequency side k*t+((-(turns side k)):ℝ)*(2*Real.pi) := by  ring
  simp only [Int.cast_neg] at he
  rwa [hm,he] at hc

private theorem local_cosBox (side : Boundary) (k : Mode) {T : QInterval} {t : ℝ}
    (h : T.Contains t) : (cosBox (reducedBox side k T)).Contains (Real.cos (frequency side k*t)) := by
  have he := Real.cos_add_int_mul_two_pi (frequency side k*t) (-(turns side k))
  have hc := cosBox_contains (reducedBox_contains side k h)
  have hm : frequency side k*t-2*Real.pi*(turns side k:ℝ) =
      frequency side k*t+((-(turns side k)):ℝ)*(2*Real.pi) := by  ring
  simp only [Int.cast_neg] at he
  rwa [hm,he] at hc

def fourierValueBox (side : Boundary) (T : QInterval) (k : Mode) (i : Fin 3) : QInterval :=
  let arg := reducedBox side k T
  let a := QInterval.point (realAmplitude side k i)
  let b := QInterval.point (imagAmplitude side k i)
  QInterval.mul (QInterval.point (countMode k))
    (QInterval.sub (QInterval.mul a (cosBox arg)) (QInterval.mul b (sinBox arg)))

def fourierDerivativeBox (side : Boundary) (T : QInterval) (k : Mode) (i : Fin 3) : QInterval :=
  let ω := frequencyBox side k
  let arg := reducedBox side k T
  let a := QInterval.point (realAmplitude side k i)
  let b := QInterval.point (imagAmplitude side k i)
  QInterval.mul (QInterval.point (countMode k)) (QInterval.mul ω
    (QInterval.sub (QInterval.mul (QInterval.neg a) (sinBox arg)) (QInterval.mul b (cosBox arg))))

def intervalSum {ι : Type*} [Fintype ι] (u : ι → QInterval) : QInterval :=
  ⟨∑ i, (u i).lo,∑ i,(u i).hi⟩

theorem intervalSum_contains {ι : Type*} [Fintype ι] {u : ι→QInterval} {v : ι→ℝ}
    (h : ∀ k, (u k).Contains (v k)) : (intervalSum u).Contains (∑ k,v k) := by
  simp only [intervalSum,QInterval.Contains,Rat.cast_sum]
  exact ⟨sum_le_sum (fun i _ => (h i).1),sum_le_sum (fun i _ => (h i).2)⟩

def finiteTraceBox (side : Boundary) (wide : Bool) (i : Fin 3) : QInterval :=
  intervalSum (fun k => fourierValueBox side (phaseBox side wide) k i)

def finiteTracePrimeBox (side : Boundary) (wide : Bool) (i : Fin 3) : QInterval :=
  intervalSum (fun k => fourierDerivativeBox side (phaseBox side wide) k i)

theorem finiteTraceBox_contains (side : Boundary) {wide : Bool} {t : ℝ}
    (ht : (phaseBox side wide).Contains t) (i : Fin 3) :
    (finiteTraceBox side wide i).Contains (finiteTrace side t i) := by
  apply intervalSum_contains
  intro k
  exact QInterval.mul_contains (QInterval.point_contains (countMode k))
    (QInterval.sub_contains
      (QInterval.mul_contains (QInterval.point_contains _) (local_cosBox side k ht))
      (QInterval.mul_contains (QInterval.point_contains _) (local_sinBox side k ht)))

theorem finiteTracePrimeBox_contains (side : Boundary) {wide : Bool} {t : ℝ}
    (ht : (phaseBox side wide).Contains t) (i : Fin 3) :
    (finiteTracePrimeBox side wide i).Contains (finiteTracePrime side t i) := by
  apply intervalSum_contains
  intro k
  have hω := QInterval.mul_contains (QInterval.point_contains (scaleQ side k)) piBox_contains
  exact QInterval.mul_contains (QInterval.point_contains (countMode k))
    (QInterval.mul_contains hω (QInterval.sub_contains
      (QInterval.mul_contains (QInterval.neg_contains (QInterval.point_contains _)) (local_sinBox side k ht))
      (QInterval.mul_contains (QInterval.point_contains _) (local_cosBox side k ht))))

theorem finiteTrace_deriv (side : Boundary) (t : ℝ) :
    HasDerivAt (finiteTrace side) (finiteTracePrime side t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  unfold finiteTrace finiteTracePrime
  apply HasDerivAt.fun_sum
  intro k _
  let w := frequency side k
  have hw : HasDerivAt (fun t : ℝ => w*t) w t := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul w
  have he := (((hw.cos).const_mul (realAmplitude side k i:ℝ)).sub
    ((hw.sin).const_mul (imagAmplitude side k i:ℝ))).const_mul (countMode k:ℝ)
  convert he using 1; simp only [w]; ring

/-- The two true chart traces are supplied with errors relative to the
frozen reference trace at a given normalized shooting phase. -/
structure TraceControl (side : Boundary) (P dP : ℝ → Spatial) : Prop where
  deriv : ∀ t, (phaseBox side true).Contains t → HasDerivAt P (dP t) t
  value_error : ∀ t, (phaseBox side true).Contains t →
    ‖P t - finiteTrace side t‖ ≤
      (((if side.val=0 then 1002/10^12 else 751/10^12 : ℚ)):ℝ)
  deriv_error : ∀ t, (phaseBox side true).Contains t →
    ‖dP t - finiteTracePrime side t‖ ≤
      (((if side.val=0 then 1343/10^10 else 544/10^10 : ℚ)):ℝ)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
