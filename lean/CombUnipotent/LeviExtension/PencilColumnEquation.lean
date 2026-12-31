import CombUnipotent.LeviExtension.PencilStringRealization
import CombUnipotent.LeviExtension.PencilColumnSign

/-! # Negation and the coordinate swap are compatible with the given symmetry -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (A : End ℂ V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V)

/-- Negation and the coordinate swap are compatible with the given symmetry. -/
theorem pencil_column_equation (ha : ∀ a b : ℂ, A (f (a, b)) = f (a, -b)) :
    ∀ a b : ℂ, (-A) (((LinearEquiv.prodComm ℂ ℂ ℂ).trans f) (a, b)) =
      ((LinearEquiv.prodComm ℂ ℂ ℂ).trans f) (a, -b) := by
  intro a b
  change (-A) (f (b, a)) = f (-b, a)
  calc
    (-A) (f (b, a)) = -(A (f (b, a))) := by simp
    _ = -f (b, -a) := by rw [ha b a]
    _ = f (-(b, -a)) := (map_neg f (b, -a)).symm
    _ = f (-b, a) := by
      have hpair : (-(b, -a) : ℂ × ℂ) = (-b, a) := by
        apply Prod.ext <;> simp
      rw [hpair]

end BMSZ.Theory.LeviExtension.Effective
