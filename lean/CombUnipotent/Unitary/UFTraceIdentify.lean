import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.UFTraceAverage
import CombUnipotent.Unitary.UFTraceExpand
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The symbol of the symmetrized trace word equals the trace of the power. -/
theorem frequency_trace_identify (B : ι → Matrix κ κ ℂ) (ξ : ι → ℝ) (r : ℕ) : (∑ t : (Fin r → ι) × Equiv.Perm (Fin r), (if (List.ofFn (t.1 ∘ t.2)).length = r then ((Fintype.card (Equiv.Perm (Fin r)) : ℂ)⁻¹ * Matrix.trace ((((List.ofFn t.1)).map B).prod)) * frequencySymbol ξ (List.ofFn (t.1 ∘ t.2)) else 0)) = Matrix.trace ((∑ i, (ξ i : ℂ) • B i) ^ r) := by
  rw [Fintype.sum_prod_type, frequency_trace_expand B ξ r]
  exact Finset.sum_congr rfl fun a _ => frequency_trace_average B ξ r a

end BMSZ.Theory.Paper.JAMS
