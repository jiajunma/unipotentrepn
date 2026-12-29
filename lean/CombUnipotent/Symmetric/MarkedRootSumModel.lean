import CombUnipotent.Symmetric.MarkedPositiveRoots
import Mathlib.LinearAlgebra.Complex.Module

/-! # Counting (4.2) on the positive roots of a diagonal Lie algebra -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The compact tangent space enters through the coroot test. The second
predicate selects the compact roots among the imaginary ones. -/
def rootCorrection {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : Basis (Fin n) ℂ V) (a : Equiv.Perm (Fin n))
    (T : Submodule ℂ (End ℂ V)) (C : Dual ℂ (diagonalLie B) → Prop) : Dual ℂ (diagonalLie B) :=
  (2 : ℂ)⁻¹ • (∑ α ∈ positives B a, if (corootMap B α).val ∈ T then α else 0) -
    ∑ α ∈ positives B a, if (corootMap B α).val ∈ T ∧ C α then α else 0

def correctionTerm {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : Basis (Fin n) ℂ V)
    (T : Submodule ℂ (End ℂ V)) (C : Dual ℂ (diagonalLie B) → Prop)
    (α : Dual ℂ (diagonalLie B)) : Dual ℂ (diagonalLie B) :=
  (2 : ℂ)⁻¹ • (if (corootMap B α).val ∈ T then α else 0) -
    (if (corootMap B α).val ∈ T ∧ C α then α else 0)

end BMSZ.Counting.Symmetric.Marked.Cartan
