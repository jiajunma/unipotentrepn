import CombUnipotent.Unitary.UFColumnEval
import CombUnipotent.Unitary.UFColumnCancel
import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An intertwiner is a fixed operator. -/
theorem columnConjugation_fixed (r : K →* Module.End ℂ V) (τ : K →* Module.End ℂ Z)
    (A : Z →ₗ[ℂ] V) (hi : ∀ k x, A (τ k x) = r k (A x)) (k : K) :
    columnConjugation r τ k A = A := by
  apply LinearMap.ext
  intro x
  rw [columnConjugation_apply, hi k⁻¹ x]
  exact (column_action_cancel r k (A x)).2

end BMSZ.Theory.Paper.JAMS
