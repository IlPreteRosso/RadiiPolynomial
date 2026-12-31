import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.Legendre.Face
import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.Model

/-!
# One Table 1 root in two coefficient norms

Send the Legendre coordinate to the half-sum of the Laurent shifts. This
contractive algebra map carries the squared equation and the error estimate.
For uniqueness even against competitors outside the image, we transport the
strict gap about the constant term of the printed center.

The direct even Laurent certificate already supplies the target bound and
uniqueness. Here the Legendre calculation alone suffices, and the map identifies
the two witnesses. The direct proof still supplies the pointwise and mean results.
-/

noncomputable section

namespace ChaosSquareRoot.Legendre

open RadiiPolynomial Metric
open RadiiPolynomial.Legendre (Series)

private theorem unit_price (n : ℕ) : ((1 : PosReal) : ℝ)^n ≤ unitWeight n := by
  change (1 : ℝ)^n ≤ 1
  simp

/-- The Legendre-to-Laurent map at the unweighted coefficient norms. -/
def toEven : CoeffSeries →A[ℝ] EvenLaurent :=
  CrossGeometry.legendreToChebyshev 1 unit_price

/-- The image of degree one determines the entire change of representation. -/
@[simp] theorem toEven_atom_one : toEven (Series.atom 1) = evenGenerator :=
  CrossGeometry.legendreToChebyshev_generator 1 unit_price

/-- The map is contractive with both Laurent copies of each nonconstant mode counted. -/
theorem norm_toEven_le (x : CoeffSeries) : ‖toEven x‖ ≤ ‖x‖ :=
  CrossGeometry.norm_legendreToChebyshev_le 1 unit_price x

/-- Both representations give the same values, including at the endpoints. -/
theorem symmetricEvalCharacter_toEven (t : ℝ) (ht : |t| ≤ 1) (x : CoeffSeries) :
    l1Chebyshev.symmetricEvalCharacter 1 t ht (toEven x) = Series.evaluate t ht x :=
  CrossGeometry.symmetricEvalCharacter_legendreToChebyshev 1 unit_price t ht x

private theorem toEven_printedCenter : toEven printedCenter = center :=
  (map_printedCenter toEven).trans (congrArg sourceCenter toEven_atom_one)

private theorem toEven_input : toEven input = ChaosSquareRoot.input :=
  (map_input toEven).trans (congrArg sourceInput toEven_atom_one)

private theorem even_center_gap :
    (0.074 : ℝ) + ‖center - (centerData.coeff 0 : ℝ) • (1 : EvenLaurent)‖ <
      (centerData.coeff 0 : ℝ) := by
  have h := norm_toEven_le (printedCenter - (centerData.coeff 0 : ℝ) • (1 : CoeffSeries))
  rw [map_sub, toEven_printedCenter, map_smul, map_one] at h
  exact (add_le_add (le_refl (0.074 : ℝ)) h).trans_lt center_remainder

/-- The image of a Legendre root with the certified error is the unique square
root in the full even Laurent ball of radius 0.074 about the mapped center. -/
theorem transfer_root (x : CoeffSeries) (hsq : x * x = input)
    (herr : ‖x - printedCenter‖ ≤ 325500 / 4403747) :
    toEven x ∈ closedBall center (0.074 : ℝ) ∧
    toEven x * toEven x = ChaosSquareRoot.input ∧
    ‖toEven x - center‖ ≤ 325500 / 4403747 ∧
    ∀ z ∈ closedBall center (0.074 : ℝ), z * z = ChaosSquareRoot.input → z = toEven x := by
  have h := (norm_toEven_le _).trans herr
  rw [map_sub, toEven_printedCenter] at h
  have hy : toEven x ∈ closedBall center (0.074 : ℝ) := by
    rw [mem_closedBall, dist_eq_norm]
    exact h.trans (by norm_num)
  have he : toEven x * toEven x = ChaosSquareRoot.input := by
    rw [← map_mul, hsq, toEven_input]
  exact ⟨hy, he, h, fun z hz hzsq =>
    SquareRoot.eq_of_center_gap _ _ _ _ _ even_center_gap.le hz hy (hzsq.trans he.symm)⟩

/-- The Legendre certificate supplies one witness for both equations, with
the same error bound in each norm and uniqueness in each entire closed ball. -/
theorem root_in_both :
    ∃ x ∈ closedBall printedCenter (0.074 : ℝ), x * x = input ∧
      ‖x - printedCenter‖ ≤ 325500 / 4403747 ∧
      (∀ z ∈ closedBall printedCenter (0.074 : ℝ), z * z = input → z = x) ∧
      toEven x ∈ closedBall center (0.074 : ℝ) ∧
      toEven x * toEven x = ChaosSquareRoot.input ∧
      ‖toEven x - center‖ ≤ 325500 / 4403747 ∧
      (∀ z ∈ closedBall center (0.074 : ℝ), z * z = ChaosSquareRoot.input → z = toEven x) ∧
      ∀ t (ht : |t| ≤ 1),
        l1Chebyshev.symmetricEvalCharacter 1 t ht (toEven x) = Series.evaluate t ht x := by
  obtain ⟨x, hx, he, hb, hu⟩ := root_with_error
  obtain ⟨hy, hf, hc, hv⟩ := transfer_root x he hb
  exact ⟨x, hx, he, hb, hu, hy, hf, hc, hv, fun t ht => symmetricEvalCharacter_toEven t ht x⟩

end ChaosSquareRoot.Legendre
