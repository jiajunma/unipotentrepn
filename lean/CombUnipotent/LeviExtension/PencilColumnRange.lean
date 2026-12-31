import CombUnipotent.LeviExtension.PencilStringRealization
import CombUnipotent.LeviExtension.PencilColumnSign

/-! # The one-term column sum of a nonzero endomorphism is nonzero -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (A : End ℂ V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V)

/-- The one-term column sum of a nonzero endomorphism is nonzero. -/
theorem pencil_column_range (h : A ≠ 0) : (sumMap (fun _ : Fin 1 => A)) ≠ 0 := by
  intro hS
  apply h
  apply LinearMap.ext
  intro x
  have hx := congrArg (fun T : End ℂ (Fin 1 → V) => T (fun _ => x) (0 : Fin 1)) hS
  exact hx

end BMSZ.Theory.LeviExtension.Effective
