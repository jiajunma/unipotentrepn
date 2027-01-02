import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.UFTracePower
import CombUnipotent.Unitary.UFTraceTerms
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The power trace is the sum over ordered labels. -/
theorem frequency_trace_expand (B : ι → Matrix κ κ ℂ) (ξ : ι → ℝ) (r : ℕ) : Matrix.trace ((∑ i, (ξ i : ℂ) • B i) ^ r) = (∑ a : Fin r → ι, Matrix.trace ((((List.ofFn a)).map B).prod) * frequencySymbol ξ (List.ofFn a)) := by
  rw [frequency_trace_power (fun i => (ξ i : ℂ) • B i) r, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun a _ => frequency_trace_terms B ξ r a

end BMSZ.Theory.Paper.JAMS
