import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.UFTraceDegree
import CombUnipotent.Unitary.UFTracePermutation
import CombUnipotent.Unitary.UFTraceNormalize
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The averaged symbol for each tuple has its original matrix trace. -/
theorem frequency_trace_average (B : ι → Matrix κ κ ℂ) (ξ : ι → ℝ) (r : ℕ) (a : Fin r → ι) :
    (∑ σ : Equiv.Perm (Fin r), (if (List.ofFn ((a, σ).1 ∘ (a, σ).2)).length = r then ((Fintype.card (Equiv.Perm (Fin r)) : ℂ)⁻¹ * Matrix.trace ((((List.ofFn (a, σ).1)).map B).prod)) * frequencySymbol ξ (List.ofFn ((a, σ).1 ∘ (a, σ).2)) else 0)) = Matrix.trace ((((List.ofFn a)).map B).prod) * frequencySymbol ξ (List.ofFn a) := by
  classical
  calc
    _ = ∑ _ : Equiv.Perm (Fin r),
        (Fintype.card (Equiv.Perm (Fin r)) : ℂ)⁻¹ *
          (Matrix.trace ((((List.ofFn a)).map B).prod) *
            frequencySymbol ξ (List.ofFn a)) := by
      refine Finset.sum_congr rfl ?_
      intro σ _
      rw [if_pos (frequency_trace_degree r (a, σ))]
      change ((Fintype.card (Equiv.Perm (Fin r)) : ℂ)⁻¹ *
          Matrix.trace ((((List.ofFn a)).map B).prod)) *
            frequencySymbol ξ (List.ofFn (a ∘ σ)) = _
      rw [frequency_trace_permutation ξ r a σ, mul_assoc]
    _ = _ := frequency_trace_normalize r _

end BMSZ.Theory.Paper.JAMS
