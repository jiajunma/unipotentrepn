import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # Finrank equality gives the required complex linear equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Finrank equality gives the required complex linear equivalence. -/
theorem pencil_column_dimension {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] : Nonempty ((Fin (finrank ℂ V) → ℂ) ≃ₗ[ℂ] V) := by
  have h : finrank ℂ (Fin (finrank ℂ V) → ℂ) = finrank ℂ V := by
    simp
  exact ⟨LinearEquiv.ofFinrankEq (Fin (finrank ℂ V) → ℂ) V h⟩

end BMSZ.Theory.LeviExtension.Effective
