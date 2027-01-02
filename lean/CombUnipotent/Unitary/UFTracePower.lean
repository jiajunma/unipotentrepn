import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.UFTraceStep
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- A power of a finite sum is the sum of all ordered products. -/
theorem frequency_trace_power (B : ι → Matrix κ κ ℂ) (r : ℕ) : (∑ i, B i) ^ r = ∑ a : Fin r → ι, (((List.ofFn a)).map B).prod := by
  induction r with
  | zero =>
      rw [pow_zero, Fintype.sum_unique, List.ofFn_zero, List.map_nil, List.prod_nil]
  | succ r ih =>
      rw [pow_succ', ih, ← frequency_trace_step B r]

end BMSZ.Theory.Paper.JAMS
