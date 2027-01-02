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

/-- Permuting the letters preserves the commutative frequency symbol. -/
theorem frequency_trace_permutation (ξ : ι → ℝ) (r : ℕ) (a : Fin r → ι) (σ : Equiv.Perm (Fin r)) : frequencySymbol ξ (List.ofFn (a ∘ σ)) = frequencySymbol ξ (List.ofFn a) := by
  exact ((Equiv.Perm.ofFn_comp_perm σ a).map (fun i => (ξ i : ℂ))).prod_eq

end BMSZ.Theory.Paper.JAMS
