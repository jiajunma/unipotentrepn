import CombUnipotent.Unitary.UFColumnIntertwines
import CombUnipotent.Unitary.UFColumnFixed
import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The fixed operators are exactly the intertwiners. -/
theorem columnConjugation_iff (r : K →* Module.End ℂ V) (τ : K →* Module.End ℂ Z) (A : Z →ₗ[ℂ] V) : (∀ k : K, columnConjugation r τ k A = A) ↔ ∀ k x, A (τ k x) = r k (A x) := by
  constructor
  · intro h k x
    exact columnConjugation_intertwines r τ A h k x
  · intro h k
    exact columnConjugation_fixed r τ A h k

end BMSZ.Theory.Paper.JAMS
