import CombUnipotent.LeviExtension.PencilColumnAmbient
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # Skewness of the one-column sum map -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (A : End ℂ V)

/-- Skewness of the one-column sum map. -/
theorem pencil_column_skew (ha : A ∈ Q.p) : (sumMap (fun _ : Fin 1 => A)) ∈ (space Q 0).g := by
  intro x y
  rw [pencil_column_ambient, pencil_column_ambient]
  exact ha.1 (x 0) (y 0)

end BMSZ.Theory.LeviExtension.Effective
