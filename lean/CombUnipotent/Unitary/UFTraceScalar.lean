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

/-- The scalar factors leave a list product without changing matrix order. -/
theorem frequency_trace_scalar (B : ι → Matrix κ κ ℂ) (ξ : ι → ℝ) (a : List ι) :
    ((a).map (fun i => (ξ i : ℂ) • B i)).prod =
      frequencySymbol ξ a • ((a).map B).prod := by
  unfold frequencySymbol
  induction a with
  | nil => simp
  | cons i a ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih, smul_mul_assoc, mul_smul_comm, mul_smul]

end BMSZ.Theory.Paper.JAMS
