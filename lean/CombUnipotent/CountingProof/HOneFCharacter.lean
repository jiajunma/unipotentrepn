import CombUnipotent.CountingProof.HeckeGram
import CombUnipotent.CountingProof.HOneFTrace
import CombUnipotent.CountingProof.HOneFMatrix

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open scoped Classical Matrix ComplexOrder

variable {G I V : Type} [Group G] [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module ℂ V]

/-- Inverse argument for a finite group character. -/
theorem finite_character_inverse [Fintype G] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (g : G) : ρ.character g⁻¹ = star (ρ.character g) := by
  let d := Module.finBasis ℂ V
  rw [actionMatrices_trace ρ d g⁻¹, actionMatrices_trace ρ d g]
  exact matrix_inverse_trace (actionMatrices ρ d) g

end BMSZ.Counting.Hecke
