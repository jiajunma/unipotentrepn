import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.UFTraceSplit
import CombUnipotent.Unitary.UFTraceCons
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The successor sum is left multiplication by the sum of the matrices. -/
theorem frequency_trace_step (B : ι → Matrix κ κ ℂ) (r : ℕ) :
    (∑ a : Fin (r+1) → ι, (((List.ofFn a)).map B).prod) = (∑ i, B i) * (∑ a : Fin r → ι, (((List.ofFn a)).map B).prod) := by
  rw [frequency_trace_split (ι := ι) r (fun a => (((List.ofFn a)).map B).prod)]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact frequency_trace_cons B r i a

end BMSZ.Theory.Paper.JAMS
