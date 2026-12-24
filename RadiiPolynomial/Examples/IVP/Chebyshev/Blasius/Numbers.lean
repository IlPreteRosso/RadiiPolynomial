import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs

/-!
# The Blasius approximation of Costin and Tanveer: data

O. Costin and S. Tanveer, *Analytical approximation of Blasius' similarity solution with rigorous
error bounds*, arXiv:1303.1416v1. The printed numbers are exact rationals. The centre of the
certificate is not in the paper; it is chosen by this example.
-/

namespace RadiiPolynomial.Examples.IVP.Chebyshev.Blasius

/-! ## The numbers of the paper -/

/-- The right end of the interval `[0, 5/2]` ((11) and (14), page 3). -/
def xEnd : ℚ := 5 / 2

/-- The numbers `p_0, ..., p_12` ((8), page 3). -/
def p : Fin 13 → ℚ :=
  ![-510 / 10445149, -18523 / 5934, -42998 / 441819, 113448 / 81151, -65173 / 22093,
    390101 / 6016, -2326169 / 9858, 4134879 / 7249, -1928001 / 1960, 20880183 / 19117,
    -1572554 / 2161, 1546782 / 5833, -1315241 / 32239]

/-- The bound for `F - F0` ((14), page 3). -/
def errF : ℚ := 4e-6

/-- The bound for `F' - F0'` ((14), page 3). -/
def errDF : ℚ := 4.5e-6

/-- The bound for `F'' - F0''` ((14), page 3). -/
def errDDF : ℚ := 3.5e-6

/-! ## The centre, chosen by this example

An approximation of `F`, `F'` and `F''` on `[0, 5/2]` in the time `t = 4/5 x - 1`, of degree 20.
Entry `k` is `2 ^ 60` times `aₖ` in the convention `a₀ + 2 ∑ aₖ Tₖ(t)`: the stored coefficients are
undoubled, and the factor `2` is in the formula. The integers were proposed by a floating-point
computation (`verify_data.py` in the reader package). No proof uses this origin: the certificate
checks the integers. -/

/-- The centre of `F`. -/
def centreNum₀ : Array ℤ :=
  #[1184921452065121792, 765208303260508160, 153622795138389248, -21776720927239040,
    -2115970914409224, 697600373083460, 135793884879139, -34294311320036, -7589976929538,
    1346140665539, 457824696065, -47376997545, -24996211179, 1054039670, 1288265954, 12792833,
    -61802461, -3707659, 2794512, 313574, -118659]

/-- The centre of `F'`. -/
def centreNum₁ : Array ℤ :=
  #[1125020304193461888, 479264072800513344, -99312981023351232, -12328871642332252,
    5215279427396221, 1213342209886986, -365523557271294, -90279084952887, 18572729512895,
    6872619744711, -811696070899, -452575393646, 22139085800, 27351861580, 215060912,
    -1505296051, -91966453, 76847794, 8879898, -3638111, -652191]

/-- The centre of `F''`. -/
def centreNum₂ : Array ℤ :=
  #[716431079699041664, -287707605518830752, -50391436781779696, 30093933755893136,
    8787147101415087, -3283854579442627, -919590577680831, 225171570361702, 91535173791635,
    -12559367403562, -7430550531927, 427769730387, 534776396048, 2699282936, -34142325101,
    -2118081571, 1984780687, 236260479, -105481820, -19484689, 5117808]

end RadiiPolynomial.Examples.IVP.Chebyshev.Blasius
