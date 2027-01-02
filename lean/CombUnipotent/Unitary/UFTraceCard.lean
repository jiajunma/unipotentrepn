import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The symmetrizing denominator is nonzero even in degree zero. -/
theorem frequency_trace_card (r : ℕ) : (Fintype.card (Equiv.Perm (Fin r)) : ℂ) ≠ 0 := by
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

end BMSZ.Theory.Paper.JAMS
