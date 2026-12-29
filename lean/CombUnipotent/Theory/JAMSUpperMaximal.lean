import CombUnipotent.Theory.JAMSUpperSolvable
import CombUnipotent.Theory.JAMSLowerTrace

/-! # Maximal solvability by the trace pairing with the strict lower part -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module
open BMSZ.Counting.Continuation.AV

theorem upper_maximal (f : Family) (n : ℕ) (C : LieSubalgebra ℂ (f.Lie n)) (hc :
    LieAlgebra.IsSolvable C) (hle : matrixUpper f n ≤ C) :
    C ≤ matrixUpper f n := by
  letI := hc
  intro x hx
  apply regular_bracket_upper x
  have hd : regularDiagonal f n ∈ C := hle (diagonal_le_upper f n (regular_mem_diagonal f n))
  obtain ⟨w, hw, he⟩ := lower_adjoint_witness (⁅x, regularDiagonal f n⁆ : f.Lie n)
  have htrace := solvable_matrix_trace C (hle hw) hx hd
  rw [he] at htrace
  rw [strictLower_trace_pair] at htrace
  have hzero := trace_pair_detects_zero htrace
  exact (strictLower_zero_iff _).mp hzero

end BMSZ.Theory.Paper.JAMS.Family
