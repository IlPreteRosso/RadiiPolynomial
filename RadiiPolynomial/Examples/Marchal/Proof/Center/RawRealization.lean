import RadiiPolynomial.Examples.Marchal.Proof.Signed.Readback
import RadiiPolynomial.Examples.Marchal.Proof.Center.CenterModel
import RadiiPolynomial.Examples.Marchal.Proof.Center.BivSum

/-! Decode all checked raw rows in the product coefficient carrier. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.PackedGamma RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open RadiiPolynomial.PackedPolynomial
open Polynomial

set_option exponentiation.threshold 1024
noncomputable section

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1 : ℝ) ≤ 11/10
  norm_num⟩

private theorem band_small (j : ℕ) : 2*band j<W := by
  unfold band
  split_ifs <;> decide

def reflectM (j : ℕ) : Model (reflectX j) :=
  centeredModel (band j) 20 80 (fun k n => center j (-k) n) (band_small j)

def derivM (j : ℕ) : Model (derivX j) :=
  centeredModel (band j) 20 80 (fun k n =>
    let (a,b) := center j k n
    (-k*b,k*a)) (band_small j)

def deltaM (s : ℤ) (j : ℕ) : Model (deltaX s j) := by
  unfold deltaX centered
  exact ⟨Meaning.leaf _ _ _ _ (band_small j),161,by
    change 2*(2^80:ℕ)^2=2^161
    norm_num⟩

def omegaM : Model RadiiPolynomial.Examples.Marchal.Internal.Residual.omega :=
  centeredModel 0 1 2 _ (by decide)

def firstM : Model firstAnchor := centeredModel 0 20 80 _ (by decide)

def meanM : Model meanAnchor := centeredModel 0 20 80 _ (by decide)

def gammaM : Model gammaAnchor :=
  ⟨Meaning.leaf 0 100 _ _ (by decide),400,by
    change (2^80:ℕ)^5=2^400
    norm_num⟩

def cubeM {r : Rect} (a : Model r) : Model (cube r) := (a.mul a).mul a
def squareM {r : Rect} (a : Model r) : Model (square r) := a.mul a

def gravityM (j : ℕ) : Model (gravity j) :=
  ((cubeM (xM 9)).mul (deltaM 1 j)).add ((cubeM (reflectM 9)).mul (deltaM 2 j))

def forceM (j : ℕ) : Model (force j) := by
  unfold force
  split
  · exact (xM 1).add ((((gravityM j).add (derivM (j+3))).add (((squareM omegaM).mul (xM 3)).scale (-1))).add
       ((omegaM.mul (xM 7)).scale 2))
  · split
    · exact ((((gravityM j).add (derivM (j+3))).add (((squareM omegaM).mul (xM 4)).scale (-1))).add
       ((omegaM.mul (xM 6)).scale (-2)))
    · exact (gravityM j).add (derivM (j+3))

def kinematicsM (j : ℕ) : Model (kinematics j) :=
  (derivM j).add ((xM (j+3)).scale (-1))

def distanceM : Model distanceRow :=
  let r := ((deltaM 1 3).mul (deltaM 1 6)).add ((deltaM 1 4).mul (deltaM 1 7))
  let s := r.add ((xM 0).mul ((deltaM 1 5).mul (deltaM 1 8)))
  (((cubeM (xM 9)).mul s).add (derivM 9)).add (xM 2)

def rawM (j : Fin 10) : Model (raw j) := by
  unfold raw
  split
  · split
    · exact firstM
    · split
      · exact meanM
      · exact gammaM
  · split
    · exact forceM j.val
    · split
      · exact kinematicsM (j.val-3)
      · exact distanceM

def rawApprox (j : Fin 10) : Family := (rawM j).value

def numerator (r : Rect) : Rect :=
  ⟨r.align r.k r.n commonDenom,r.k,r.n,commonDenom⟩

def numeratorMeaning {r : Rect} (a : Meaning r) : Meaning (numerator r) where
  re := alignedComponent (commonDenom/r.den:ℕ) (r.k-r.k) (r.n-r.n) a.re
  im := alignedComponent (commonDenom/r.den:ℕ) (r.k-r.k) (r.n-r.n) a.im
  re_box := alignedBox a.re_box le_rfl le_rfl _
  im_box := alignedBox a.im_box le_rfl le_rfl _
  re_flat := flat_aligned _ _ a.re_flat _ _ _
  im_flat := flat_aligned _ _ a.im_flat _ _ _

theorem indexed_iff_abs (k n : ℕ) (p : ℤ×ℤ) :
    indexed k n p ↔ p.1.natAbs ≤ k ∧ p.2.natAbs ≤ n := by
  unfold indexed
  omega

set_option maxHeartbeats 1200000 in
theorem rawApprox_coeff (j : Fin 10) (p : ℤ × ℤ) :
    toRealSeq (rawApprox j) p = (commonDenom:ℂ)⁻¹ * gauss (rawCoeff j p.1 p.2).1 (rawCoeff j p.1 p.2).2 := by
  let a := (rawM j).data
  let b := numeratorMeaning a
  have hb : realize b = realize a :=
    normalized_align (k := (raw j).k) (n := (raw j).n) (den := commonDenom)
      a le_rfl le_rfl (raw_sizes j).2.2 (by norm_num [commonDenom,scaleNat]) (rawM j).den_ne
  change toRealSeq (realize a) p = _
  rw [← hb, realize_coeff]
  change (if indexed (raw j).k (raw j).n p then
    valueCoeff b (p.1+(raw j).k).toNat (p.2+(raw j).n).toNat else 0) = _
  by_cases hidx : indexed (raw j).k (raw j).n p
  · rw [ite_eq_left hidx]
    have h := (indexed_iff_abs _ _ _).mp hidx
    have hl : (p.1+(raw j).k).toNat < W := by have hw := (raw_sizes j).1; omega
    have hr := b.re_coeff hl (raw_sizes j).1 (p.2+(raw j).n).toNat
    have hi := b.im_coeff hl (raw_sizes j).1 (p.2+(raw j).n).toNat
    have he := rawCoefficient j p.1 p.2 h.1 h.2
    change (((rawNumerator j).re.poly.coeff _, (rawNumerator j).im.poly.coeff _)) = _ at he
    change ((b.re.coeff _).coeff _) = (rawNumerator j).re.poly.coeff _ at hr
    change ((b.im.coeff _).coeff _) = (rawNumerator j).im.poly.coeff _ at hi
    rw [valueCoeff, hr, hi,show (numerator (raw j)).den = commonDenom from rfl]
    have hz := congrArg (fun z : ℤ×ℤ => (commonDenom:ℂ)⁻¹ * gauss z.1 z.2) he
    exact hz
  · rw [ite_eq_right hidx]
    have h : ¬(p.1.natAbs ≤ (raw j).k ∧ p.2.natAbs ≤ (raw j).n) :=
      fun he => hidx ((indexed_iff_abs _ _ _).mpr he)
    simp [rawCoeff,rawDimensions_at,h,gauss]

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
