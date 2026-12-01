import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectBlock0

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectBlock1

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectBlock2

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectBlock3

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectBlock4

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectBlock5

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectBlock6

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectBlock7

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectBlock8

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectBlock9

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectBlock10

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectBlock11

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectBlock12

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectBlock13

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectBlock14

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectBlock15

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectBlock16

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectBlock17

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectBlock18

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
theorem every_finite_defect_column (o : Label) (j : Fin dim) : entryBudget o j.val := by
  have hj : j.val < 1208 := j.isLt
  by_cases h0 : j.val < 64
  · exact extract_entry o (defect_block_00 o) (by omega) (by omega)
  by_cases h1 : j.val < 128
  · exact extract_entry o (defect_block_01 o) (by omega) (by omega)
  by_cases h2 : j.val < 192
  · exact extract_entry o (defect_block_02 o) (by omega) (by omega)
  by_cases h3 : j.val < 256
  · exact extract_entry o (defect_block_03 o) (by omega) (by omega)
  by_cases h4 : j.val < 320
  · exact extract_entry o (defect_block_04 o) (by omega) (by omega)
  by_cases h5 : j.val < 384
  · exact extract_entry o (defect_block_05 o) (by omega) (by omega)
  by_cases h6 : j.val < 448
  · exact extract_entry o (defect_block_06 o) (by omega) (by omega)
  by_cases h7 : j.val < 512
  · exact extract_entry o (defect_block_07 o) (by omega) (by omega)
  by_cases h8 : j.val < 576
  · exact extract_entry o (defect_block_08 o) (by omega) (by omega)
  by_cases h9 : j.val < 640
  · exact extract_entry o (defect_block_09 o) (by omega) (by omega)
  by_cases h10 : j.val < 704
  · exact extract_entry o (defect_block_10 o) (by omega) (by omega)
  by_cases h11 : j.val < 768
  · exact extract_entry o (defect_block_11 o) (by omega) (by omega)
  by_cases h12 : j.val < 832
  · exact extract_entry o (defect_block_12 o) (by omega) (by omega)
  by_cases h13 : j.val < 896
  · exact extract_entry o (defect_block_13 o) (by omega) (by omega)
  by_cases h14 : j.val < 960
  · exact extract_entry o (defect_block_14 o) (by omega) (by omega)
  by_cases h15 : j.val < 1024
  · exact extract_entry o (defect_block_15 o) (by omega) (by omega)
  by_cases h16 : j.val < 1088
  · exact extract_entry o (defect_block_16 o) (by omega) (by omega)
  by_cases h17 : j.val < 1152
  · exact extract_entry o (defect_block_17 o) (by omega) (by omega)
  exact extract_entry o (defect_block_18 o) (by omega) (by omega)
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
