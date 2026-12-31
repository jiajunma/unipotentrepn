import CombUnipotent.LeviExtension.PencilStringRealization
import CombUnipotent.LeviExtension.PencilColumnSign

/-! # A one-term pointwise sum commutes with negation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (A : End ℂ V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V)

/-- A one-term pointwise sum commutes with negation. -/
theorem pencil_column_sum (A : End ℂ V) : sumMap (fun _ : Fin 1 => -A) = -(sumMap (fun _ : Fin 1 => A)) := by
  apply LinearMap.ext
  intro x
  funext i
  rfl

end BMSZ.Theory.LeviExtension.Effective
