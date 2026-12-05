import RadiiPolynomial.Certification.IVP.Chebyshev

/-!
# Exact finite data for Chebyshev rotation

The two centre rows store modes `0,…,4` with geometric weight `2`. The
physical expansion doubles the strictly positive stored modes. The finite
return matrix and comparison matrix are the supplied rational proposals.
The checks use these exact rational entries.
-/

open RadiiPolynomial MvPolyBridge

namespace Rotation.Chebyshev

private def centerRows : Array (Array ℚ) :=
  #[
    #[(777251 / 786432), (-1529 / 196608), (-761 / 393216), (1 / 196608), (1 / 1572864)],
    #[(763 / 6144), (507 / 8192), (-1 / 4096), (-1 / 24576), 0]
  ]

private def returnBlocks : Array (Array (Array (Array ℚ))) :=
  #[
    #[
      #[
        #[(-64771 / 65536), (2039 / 262144), (507 / 262144), (-1 / 262144), 0],
        #[(260441 / 262144), (129795 / 262144), (-255 / 131072), (-85 / 262144), 0],
        #[(-64579 / 131072), (1361 / 262144), (8245 / 32768), (-1 / 262144), (-21 / 262144)],
        #[(43053 / 131072), (-849 / 262144), (-169 / 262144), (21867 / 131072), 0],
        #[(-16145 / 65536), (297 / 131072), (105 / 262144), 0, (32779 / 262144)]
      ],
      #[
        #[(32555 / 262144), (507 / 8192), (-1 / 4096), (-11 / 262144), 0],
        #[(-24483 / 262144), (-16309 / 262144), (-4059 / 262144), (11 / 262144), (1 / 262144)],
        #[(10863 / 131072), (12195 / 262144), (-43 / 262144), (-1375 / 262144), 0],
        #[(-12197 / 262144), (-337 / 16384), (1393 / 262144), (1 / 65536), (-683 / 262144)],
        #[(2371 / 65536), (4043 / 262144), (-19 / 262144), (681 / 262144), 0]
      ]
    ],
    #[
      #[
        #[(-32555 / 262144), (-507 / 8192), (1 / 4096), (11 / 262144), 0],
        #[(24483 / 262144), (16309 / 262144), (4059 / 262144), (-11 / 262144), (-1 / 262144)],
        #[(-10863 / 131072), (-12195 / 262144), (43 / 262144), (1375 / 262144), 0],
        #[(12197 / 262144), (337 / 16384), (-1393 / 262144), (-1 / 65536), (683 / 262144)],
        #[(-2371 / 65536), (-4043 / 262144), (19 / 262144), (-681 / 262144), 0]
      ],
      #[
        #[(-64771 / 65536), (2039 / 262144), (507 / 262144), (-1 / 262144), 0],
        #[(260441 / 262144), (129795 / 262144), (-255 / 131072), (-85 / 262144), 0],
        #[(-64579 / 131072), (1361 / 262144), (8245 / 32768), (-1 / 262144), (-21 / 262144)],
        #[(43053 / 131072), (-849 / 262144), (-169 / 262144), (21867 / 131072), 0],
        #[(-16145 / 65536), (297 / 131072), (105 / 262144), 0, (32779 / 262144)]
      ]
    ]
  ]

private def comparisonBlocks : Array (Array (Array (Array ℚ))) :=
  #[
    #[
      #[
        #[-1, 0, 0, 0, 0],
        #[2, 2, 0, 0, 0],
        #[-2, 0, 4, 0, 0],
        #[2, 0, 0, 6, 0],
        #[-2, 0, 0, 0, 8]
      ],
      #[
        #[0, (1 / 8), 0, 0, 0],
        #[0, 0, (1 / 8), 0, 0],
        #[0, (-1 / 8), 0, (1 / 8), 0],
        #[0, 0, (-1 / 8), 0, (1 / 8)],
        #[0, 0, 0, (-1 / 8), 0]
      ]
    ],
    #[
      #[
        #[0, (-1 / 8), 0, 0, 0],
        #[0, 0, (-1 / 8), 0, 0],
        #[0, (1 / 8), 0, (-1 / 8), 0],
        #[0, 0, (1 / 8), 0, (-1 / 8)],
        #[0, 0, 0, (1 / 8), 0]
      ],
      #[
        #[-1, 0, 0, 0, 0],
        #[2, 2, 0, 0, 0],
        #[-2, 0, 4, 0, 0],
        #[2, 0, 0, 6, 0],
        #[-2, 0, 0, 0, 8]
      ]
    ]
  ]

/-- The finite arrays use `blocks[l][j][k][i]` for output component `l`,
input component `j`, column `k`, and row `i`. Additional column indices
use the empty array. -/
def q : IVP.HeadData 2 4 where
  A_col l j k := (((returnBlocks[l.val]!)[j.val]!)[k]?).getD #[]
  DF_col l j k := (((comparisonBlocks[l.val]!)[j.val]!)[k]?).getD #[]
  abar_Q l := centerRows[l.val]!
  ν_q := 2
  habar_size := by decide

theorem headColumns_haveSize :
    ∀ (l j : Fin 2) (k : Fin 5), (q.A_col l j k).size = 5 ∧ (q.DF_col l j k).size = 5 := by
  decide +kernel

def f (l : Fin 2) : CompPoly 2 :=
  if l = 0 then .smul (-1 / 8) (.X 1) else .smul (1 / 8) (.X 0)

def pQ (l : Fin 2) : ℚ := if l = 0 then 1 else 0

def ν : PosReal := ⟨2, by norm_num⟩

theorem hν : (ν : ℝ) = (q.ν_q : ℝ) := by
  change (2 : ℝ) = ((2 : ℚ) : ℝ)
  norm_num

local instance : Fact (1 ≤ (ν : ℝ)) := ⟨by change (1 : ℝ) ≤ 2; norm_num⟩

def d := ChebyshevIVP.ofHeadData q ν hν

def C : ChebyshevIVP.ChebCertQ 2 where
  Y₀ := 1 / 65536
  Z₀ := 1 / 1000
  Z₁ := 1 / 5
  Z₂ := 0
  r₀ := 1 / 4096
  R := fun _ => 9 / 8
  K := 1 / 4
  ε := 9 / 100
  C := 3
  B := 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checks : C.Checks q f pQ := by decide +kernel

end Rotation.Chebyshev
