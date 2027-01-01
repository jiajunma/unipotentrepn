import CombUnipotent.CountingProof.HeckeGram
import CombUnipotent.CountingProof.HOneFCoordinate

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open scoped Classical Matrix ComplexOrder

variable {G I V : Type} [Group G] [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module ℂ V]

/-- Computing the character in the chosen basis. -/
theorem actionMatrices_trace [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (d : Basis I ℂ V) (g : G) : ρ.character g = Matrix.trace (actionMatrices ρ d g) := by
  change LinearMap.trace ℂ V (ρ g) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ d, actionMatrices_apply]

end BMSZ.Counting.Hecke
