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

/-- The ordered matrix product of a tuple separates its first factor. -/
theorem frequency_trace_cons (B : ι → Matrix κ κ ℂ) (r : ℕ) (i : ι) (a : Fin r → ι) : (((List.ofFn (Fin.cons (α := fun _ => ι) i a))).map B).prod = B i * (((List.ofFn a)).map B).prod := by
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, List.map_cons, List.prod_cons]

end BMSZ.Theory.Paper.JAMS
