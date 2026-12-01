import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.MassReadback
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.TailSymbols

noncomputable section
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

def packetMoment (p : TailPacket) : Power → ℤ → ℤ
  | .zero => p.get p.c0 | .one => p.get p.c1 | .two => p.get p.c2

private theorem massDen_pos (w : WaveCase) : 0 < (tailPacket w).den := by
  change 0<weightDen w*w.ud
  cases w <;> decide

theorem moment_read (w : WaveCase) (k : Power) (i : ℤ) :
    (composedMoment (archiveW w) (band w.data) (centerCoeff w.data) k).coeff i =
      (packetMoment (tailPacket w) k i:ℂ)/((tailPacket w).den:ℂ) := by
  rw [checked_moment_at]
  change (momentAt w (powerIndex k) i:ℂ)/_ = _ / ((weightDen w*w.ud:ℕ):ℂ)
  rw [Nat.cast_mul]
  cases k <;> rfl

theorem moment_mass (w : WaveCase) (k : Power) :
    kernelMass (composedMoment (archiveW w) (band w.data) (centerCoeff w.data) k) =
      (((tailPacket w).intMass (packetMoment (tailPacket w) k):ℕ):ℝ)/((tailPacket w).den:ℝ) := by
  let P:=tailPacket w
  have he := bandMass (composedMoment (archiveW w) (band w.data) (centerCoeff w.data) k)
    (2*P.N) (P.den:ℝ) (by exact_mod_cast massDen_pos w) (packetMoment P k)
    (fun i => by simpa only [Complex.ofReal_natCast] using moment_read w k i)
    (fun i hi => by cases k <;> simp [packetMoment,TailPacket.get,not_le.mpr hi])
  simpa only [TailPacket.intMass,intBandMass,show 2*(2*P.N)=4*P.N by omega,Nat.cast_mul,Nat.cast_ofNat] using he

def betaFor (w : WaveCase) : ℝ := (bNumerator w:ℝ)/bDenominator w

private theorem one_coeff (i : ℤ) : (1:Kernel).coeff i = if i=0 then 1 else 0 := by
  change (Finsupp.single 0 (1:ℂ)) i = _
  simp [Finsupp.single_apply,eq_comm]

private theorem leading_scalar (q : Prop) [Decidable q] (bn bd dw du x y : ℂ)
    (hb:bd≠0) (hw:dw≠0) (hu:du≠0) :
    (if q then 1 else 0) - x/dw + 2*(bn/bd)*(y/(dw*du)) =
      ((if q then bd*(dw*du) else 0)-bd*du*x+2*bn*y)/(bd*(dw*du)) := by
  split_ifs <;> field_simp; ring

theorem leading_read (w : WaveCase) (i : ℤ) :
    (leadingDefect (archiveW w) (composedMoment (archiveW w) (band w.data) (centerCoeff w.data) .zero)
      (betaFor w)).coeff i =
      ((tailPacket w).leadNum (bNumerator w) (bDenominator w) i:ℂ)/
      ((bDenominator w:ℂ)*((tailPacket w).den:ℂ)) := by
  have hb : (bDenominator w:ℂ)≠0 := by cases w <;> norm_num [bDenominator]
  have hw : (weightDen w:ℂ)≠0 := by cases w <;> norm_num [weightDen,gravityTailDen]
  have hu : (w.ud:ℂ)≠0 := by cases w <;> norm_num [WaveCase.ud]
  have hD : ((tailPacket w).den:ℂ)=(weightDen w:ℂ)*(w.ud:ℂ) := Nat.cast_mul _ _
  have hN : (tailPacket w).N=w.data.order := rfl
  have hU : (tailPacket w).ud=w.ud := rfl
  have hW : (tailPacket w).weight=weightData w := rfl
  have hI : ((if i=0 then bDenominator w*((tailPacket w).den:ℤ) else 0 : ℤ):ℂ) =
      if i=0 then (bDenominator w:ℂ)*((tailPacket w).den:ℂ) else 0 := by split_ifs <;> push_cast <;> rfl
  simp only [leadingDefect,AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_sub,
    AddMonoidAlgebra.coeff_smul_apply,Finsupp.add_apply,Finsupp.sub_apply,archiveW_at,moment_read,
    one_coeff,smul_eq_mul,betaFor,Complex.ofReal_div,Complex.ofReal_intCast,packetMoment,
    TailPacket.leadNum,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,
    hI,hN,hW,hU,hD]
  exact leading_scalar (i=0) _ _ _ _ _ _ hb hw hu

theorem leading_mass (w : WaveCase) :
    kernelMass (leadingDefect (archiveW w) (composedMoment (archiveW w) (band w.data) (centerCoeff w.data) .zero)
        (betaFor w)) =
      (((tailPacket w).intMass ((tailPacket w).leadNum (bNumerator w) (bDenominator w)):ℕ):ℝ)/
      ((bDenominator w:ℝ)*((tailPacket w).den:ℝ)) := by
  let P:=tailPacket w
  have hb : (0:ℝ)<bDenominator w := by cases w <;> norm_num [bDenominator]
  have hd : (0:ℝ)<P.den := by exact_mod_cast massDen_pos w
  have he:=bandMass _ (2*P.N) ((bDenominator w:ℝ)*P.den) (mul_pos hb hd)
    (P.leadNum (bNumerator w) (bDenominator w)) (fun i => by
      simpa only [Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_natCast] using leading_read w i) (by
      intro i hi
      have hne : i≠0 := by rintro rfl;simp at hi
      simp [TailPacket.leadNum,TailPacket.get,rawMode,hne,not_le.mpr hi,show ¬ i.natAbs≤P.N by omega])
  simpa only [TailPacket.intMass,intBandMass,show 2*(2*P.N)=4*P.N by omega,Nat.cast_mul,Nat.cast_ofNat] using he

theorem qq_budget_actual (w : WaveCase) :
    qqBudget (archiveW w) (band w.data) (centerCoeff w.data) (betaFor w) (circleCap w) (invCap w) w.data.order
      ≤ (qqCap w:ℝ) := by
  apply le_trans _ (Rat.cast_le.mpr (checked_tail_masses w))
  rw [qqBudget,leading_mass,moment_mass,moment_mass,moment_mass]
  unfold qqNumber
  push_cast
  rfl

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
