import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.UFTraceScalar
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The trace of a weighted tuple is its unweighted trace times the scalar symbol. -/
theorem frequency_trace_terms (B : ι → Matrix κ κ ℂ) (ξ : ι → ℝ) (r : ℕ) (a : Fin r → ι) : Matrix.trace ((((List.ofFn a)).map (fun i => (ξ i : ℂ) • B i)).prod) = Matrix.trace ((((List.ofFn a)).map B).prod) * frequencySymbol ξ (List.ofFn a) := by
  rw [frequency_trace_scalar B ξ (List.ofFn a), Matrix.trace_smul, smul_eq_mul, mul_comm]

end BMSZ.Theory.Paper.JAMS
