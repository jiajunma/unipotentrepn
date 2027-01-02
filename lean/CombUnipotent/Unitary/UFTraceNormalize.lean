import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.UFTraceCard
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The full permutation average of a fixed scalar is that scalar. -/
theorem frequency_trace_normalize (r : ℕ) (z : ℂ) : (∑ _ : Equiv.Perm (Fin r), (Fintype.card (Equiv.Perm (Fin r)) : ℂ)⁻¹ * z) = z := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (frequency_trace_card r), one_mul]

end BMSZ.Theory.Paper.JAMS
