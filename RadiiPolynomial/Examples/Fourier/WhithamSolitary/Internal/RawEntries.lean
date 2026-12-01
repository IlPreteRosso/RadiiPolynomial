import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ActualOps
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.MassReadback
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.TailRaw
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.QQCase
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.KernelEntries
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

private def cRead (P : TailPacket) (i j : ℤ) : ℤ × ℤ × ℤ :=
  let m:=i-j
  let c0:=P.get P.c0 m
  (rawMode P.N P.weight m*(P.ud:ℤ), c0,
    j^2*c0+2*j*P.get P.c1 m+P.get P.c2 m)

private def rawValue (P : TailPacket) (a h : ℝ) (t : ℤ × ℤ × ℤ) : ℝ :=
  ((t.1:ℝ)+2*((t.2.1:ℝ)+a*(t.2.2:ℝ))/h)/(P.den:ℝ)

private theorem number_identity (x c₀ c₁ c₂ j : ℤ) (a e : ℝ) (dw du : ℕ)
    (hE:e≠0) (hLam : 1+a*(j:ℝ)^2≠0) (hw : (dw:ℝ)≠0) (hu : (du:ℝ)≠0) :
    (x:ℂ)/dw + 2*((((1/e:ℝ):ℂ))*((c₀:ℂ)/(dw*du:ℕ))+
      (((2*a*j/(e*(1+a*(j:ℝ)^2)):ℝ):ℂ))*((c₁:ℂ)/(dw*du:ℕ))+
      (((a/(e*(1+a*(j:ℝ)^2)):ℝ):ℂ))*((c₂:ℂ)/(dw*du:ℕ))) =
      (((((x*(du:ℤ):ℤ):ℝ)+2*((c₀:ℝ)+a*((j^2*c₀+2*j*c₁+c₂:ℤ):ℝ))/
        (e*(1+a*(j:ℝ)^2)))/(dw*du:ℕ):ℝ):ℂ) := by
  have h (x c₀ c₁ c₂ j : ℝ) (hc : 1+a*j^2≠0) :
    x/dw+2*(1/e*(c₀/(dw*du))+
      2*a*j/(e*(1+a*j^2))*(c₁/(dw*du)) + a/(e*(1+a*j^2))*(c₂/(dw*du))) =
      (x*du+2*(c₀+a*(j^2*c₀+2*j*c₁+c₂))/(e*(1+a*j^2)))/(dw*du) := by
    field_simp;ring
  have hm := congrArg (fun z : ℝ => (z:ℂ)) (h x c₀ c₁ c₂ j hLam)
  push_cast at hm ⊢
  exact hm

theorem W_D_single (w : WaveCase) (i j : ℤ) :
    represent (archiveW w) (D w (basisMode j)) i =
      (rawValue (tailPacket w) (alpha (caseModel w) w.data)
        (cellEll (caseModel w) w.data j * lambdaAt (alpha (caseModel w) w.data) j)
        (cRead (tailPacket w) i j) : ℂ) := by
  let a:=alpha (caseModel w) w.data
  let e:=cellEll (caseModel w) w.data j
  have hp : (0:ℝ)<lambdaAt a j := by
    have hν:=caseLift w
    unfold a lambdaAt alpha;positivity
  have he : e≠0 := by
    have hg:=caseGap w (cellFrequency w.data.halfWidth j)
    change (caseModel w).gap≤|e| at hg
    intro hz;rw [hz,abs_zero] at hg;exact ((caseModel w).gap_pos.not_ge hg)
  have hw : (weightDen w:ℝ)≠0 := by cases w <;> norm_num [weightDen,gravityTailDen]
  have hu : (w.ud:ℝ)≠0 := by cases w <;> norm_num [WaveCase.ud]
  unfold D cellDerivative
  rw [weighted_single_column,archiveW_at,moment_read,moment_read,moment_read]
  let p:=tailPacket w
  exact number_identity (rawMode p.N p.weight (i-j)) (p.get p.c0 (i-j)) (p.get p.c1 (i-j))
    (p.get p.c2 (i-j)) j a e p.wd p.ud he hp.ne' hw hu

private theorem value_join (P : TailPacket) (a h : ℝ) (v w : ℤ × ℤ × ℤ) :
    rawValue P a h v+rawValue P a h w =
      rawValue P a h (v.1+w.1,v.2.1+w.2.1,v.2.2+w.2.2) := by
  unfold rawValue;push_cast;ring

theorem W_D_paired (w : WaveCase) (i j : ℕ) :
    represent (archiveW w) (D w (pairedMode j)) i=(boundaryValue w i j:ℂ) := by
  have hd (k : ℤ) : cellEll (caseModel w) w.data k*lambdaAt (alpha (caseModel w) w.data) k =
      cellLinearSymbol (caseModel w) w.data.halfWidth k.natAbs := by
    rw [ell_abs,lambda_signed,cellLinearSymbol,cellLiftSymbol]
    have hs : (cellFrequency w.data.halfWidth k)^2=(cellFrequency w.data.halfWidth k.natAbs)^2 := by
      cases k with
      | ofNat n => rfl
      | negSucc n => unfold cellFrequency;simp [Int.natAbs];ring
    rw [hs];rfl
  by_cases z : j=0
  · subst j
    rw [pairedMode,ite_eq_left rfl,add_zero,W_D_single,hd]
    simp [boundaryValue,rawValue,boundaryNumerators,cRead,Int.natAbs_zero]
  · rw [pairedMode,ite_eq_right z,map_add,map_add]
    change represent (archiveW w) (D w (basisMode j)) i+
      represent (archiveW w) (D w (basisMode (-(j:ℤ)))) i=_
    rw [W_D_single,W_D_single,hd,hd]
    simp only [Int.natAbs_neg,Int.natAbs_natCast,← Complex.ofReal_add,value_join]
    unfold boundaryValue rawValue cRead boundaryNumerators
    simp [z];ring

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
