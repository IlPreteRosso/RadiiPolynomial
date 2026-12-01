import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.FlowCoefficients

/-! Native integer evaluator on one dyadic grid for the Taylor jet.
The quotient directions are chosen outwards at every product. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting

structure FixedInterval where
  lo : ℤ
  hi : ℤ

namespace FixedInterval

def scale : ℤ := 2^82

def ofQ (I : QInterval) : FixedInterval :=
  ⟨⌊I.lo*(scale:ℚ)⌋,⌈I.hi*(scale:ℚ)⌉⟩

def toQ (I : FixedInterval) : QInterval :=
  ⟨(I.lo:ℚ)/scale,(I.hi:ℚ)/scale⟩

def point (x : ℚ) : FixedInterval := ofQ (QInterval.point x)

def add (x y : FixedInterval) : FixedInterval := ⟨x.lo+y.lo,x.hi+y.hi⟩

def sub (x y : FixedInterval) : FixedInterval := ⟨x.lo-y.hi,x.hi-y.lo⟩

def mul (x y : FixedInterval) : FixedInterval :=
  let l := min (min (x.lo*y.lo) (x.lo*y.hi)) (min (x.hi*y.lo) (x.hi*y.hi))
  let u := max (max (x.lo*y.lo) (x.lo*y.hi)) (max (x.hi*y.lo) (x.hi*y.hi))
  ⟨l/scale,-((-u)/scale)⟩

def mag (x : FixedInterval) : ℤ := max (-x.lo) x.hi

def art : Arithmetic FixedInterval := ⟨point,add,sub,mul⟩

end FixedInterval

open FixedInterval

def intTime (wide : Bool) : FixedInterval := ofQ (timeBox wide)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
