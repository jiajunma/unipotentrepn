import CombUnipotent.LeviExtension.PencilColumnZero
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # The residual is nilpotent with the zero case treated separately -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The residual is nilpotent with the zero case treated separately. -/
theorem pencil_column_nonzero (n : ℕ) : IsNilpotent (pencilStringResidual (V := V) n) := by
  cases n with
  | zero =>
      refine ⟨1, ?_⟩
      simp [pencilStringResidual]
  | succ m =>
      refine ⟨m + 1, ?_⟩
      exact pencil_column_zero (V := V) (m + 1)

end BMSZ.Theory.LeviExtension.Effective
