import CombUnipotent.Analytic.MatrixNilpotentProfile
import CombUnipotent.Analytic.MatrixPrincipalProfile
import CombUnipotent.Analytic.MatrixPrincipalString
import CombUnipotent.Analytic.ChainTriples
import CombUnipotent.Analytic.ChainCyclic
import CombUnipotent.Analytic.ChainMinimum
import CombUnipotent.Analytic.MatrixChainBridge

/-! # The nilpotence index of the principal shift -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting BMSZ.Orbit BMSZ.Orbit.StringSpace
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_string_order (n : ℕ) (k : ℕ) :
    matrixRaising n ^ k = 0 ↔ n ≤ k := by
  rw [← matrix_chain_rank_test, matrix_string_ranks, Nat.sub_eq_zero_iff_le]

end BMSZ.Counting.Analytic
