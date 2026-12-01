import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck0
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck1
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck2
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck3
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck4
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck5
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck6
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck7
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck8
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck9
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck10
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck11
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck12
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck13
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck14
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck15
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck16
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck17
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck18
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck19
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck20
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck21
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck22
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck23
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck24
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck25
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck26
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck27
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck28
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck29
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck30
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck31
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck32
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck33
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck34
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCheck35

/-! The certificate carries each signed multiplier together with its
already checked geometry and magnitude budget. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

abbrev groupCount : ℕ := 36

structure VerifiedMultiplier where
  table : MultiplierTable
  geometry : geometryCheck table
  modes : modeBudgetCheck table = true

def catalogueData : Array VerifiedMultiplier := #[
  ⟨group0,group0_geometry,group0_modes⟩,
  ⟨group1,group1_geometry,group1_modes⟩,
  ⟨group2,group2_geometry,group2_modes⟩,
  ⟨group3,group3_geometry,group3_modes⟩,
  ⟨group4,group4_geometry,group4_modes⟩,
  ⟨group5,group5_geometry,group5_modes⟩,
  ⟨group6,group6_geometry,group6_modes⟩,
  ⟨group7,group7_geometry,group7_modes⟩,
  ⟨group8,group8_geometry,group8_modes⟩,
  ⟨group9,group9_geometry,group9_modes⟩,
  ⟨group10,group10_geometry,group10_modes⟩,
  ⟨group11,group11_geometry,group11_modes⟩,
  ⟨group12,group12_geometry,group12_modes⟩,
  ⟨group13,group13_geometry,group13_modes⟩,
  ⟨group14,group14_geometry,group14_modes⟩,
  ⟨group15,group15_geometry,group15_modes⟩,
  ⟨group16,group16_geometry,group16_modes⟩,
  ⟨group17,group17_geometry,group17_modes⟩,
  ⟨group18,group18_geometry,group18_modes⟩,
  ⟨group19,group19_geometry,group19_modes⟩,
  ⟨group20,group20_geometry,group20_modes⟩,
  ⟨group21,group21_geometry,group21_modes⟩,
  ⟨group22,group22_geometry,group22_modes⟩,
  ⟨group23,group23_geometry,group23_modes⟩,
  ⟨group24,group24_geometry,group24_modes⟩,
  ⟨group25,group25_geometry,group25_modes⟩,
  ⟨group26,group26_geometry,group26_modes⟩,
  ⟨group27,group27_geometry,group27_modes⟩,
  ⟨group28,group28_geometry,group28_modes⟩,
  ⟨group29,group29_geometry,group29_modes⟩,
  ⟨group30,group30_geometry,group30_modes⟩,
  ⟨group31,group31_geometry,group31_modes⟩,
  ⟨group32,group32_geometry,group32_modes⟩,
  ⟨group33,group33_geometry,group33_modes⟩,
  ⟨group34,group34_geometry,group34_modes⟩,
  ⟨group35,group35_geometry,group35_modes⟩]

theorem catalogueSize : catalogueData.size=groupCount := rfl

def catalogueEntry (i : Fin groupCount) : VerifiedMultiplier :=
  catalogueData[i.val]'(catalogueSize.symm ▸ i.isLt)

def catalogue (i : Fin groupCount) : MultiplierTable := (catalogueEntry i).table

def groupCatalogue : Array MultiplierTable := Array.ofFn catalogue

theorem catalogue_geometry (i : Fin groupCount) : geometryCheck (catalogue i) :=
  (catalogueEntry i).geometry

theorem catalogue_modes (i : Fin groupCount) : modeBudgetCheck (catalogue i) = true :=
  (catalogueEntry i).modes

end RadiiPolynomial.Examples.Marchal.Internal.Validation
