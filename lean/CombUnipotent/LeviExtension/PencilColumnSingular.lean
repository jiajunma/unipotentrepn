import CombUnipotent.LeviExtension.PencilStringRealization
import CombUnipotent.LeviExtension.PencilColumnSign

/-! # The zeroth shift vanishes on its only coordinate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (A : End ℂ V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V)

/-- The zeroth shift vanishes on its only coordinate. -/
theorem pencil_column_singular {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (Q : ClassicalSpace V) (A : End ℂ V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V) : (shift 0 : End ℂ (Fin 1 → V)) = 0 := by
  apply LinearMap.ext
  intro x
  apply funext
  intro i
  simp only [LinearMap.zero_apply, Pi.zero_apply]
  have hi : i = Fin.last 0 := by omega
  rw [hi]
  exact BMSZ.Orbit.StringSpace.last x

end BMSZ.Theory.LeviExtension.Effective
