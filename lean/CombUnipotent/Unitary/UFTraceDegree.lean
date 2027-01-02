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

/-- Every reordered tuple contributes in the required degree. -/
theorem frequency_trace_degree (r : ℕ) (t : (Fin r → ι) × Equiv.Perm (Fin r)) : (List.ofFn (t.1 ∘ t.2)).length = r := by
  rw [List.length_ofFn]

end BMSZ.Theory.Paper.JAMS
