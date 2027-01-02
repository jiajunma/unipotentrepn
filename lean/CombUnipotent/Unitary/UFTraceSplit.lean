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

/-- Summing over tuples splits off the first entry. -/
theorem frequency_trace_split (r : ℕ) (f : (Fin (r + 1) → ι) → Matrix κ κ ℂ) :
    (∑ a, f a) = ∑ i : ι, ∑ a : Fin r → ι, f (Fin.cons (α := fun _ => ι) i a) := by
  classical
  calc
    (∑ a, f a) =
        ∑ x : ι × (Fin r → ι),
          f (Fin.cons (α := fun _ => ι) x.1 x.2) :=
      ((Fin.consEquiv (fun _ : Fin (r + 1) => ι)).sum_comp f).symm
    _ = ∑ i : ι, ∑ a : Fin r → ι,
          f (Fin.cons (α := fun _ => ι) i a) := by
      simp only [Fintype.sum_prod_type]

end BMSZ.Theory.Paper.JAMS
