import CombUnipotent.LeviExtension.PencilDoubleWitness
import CombUnipotent.LeviExtension.PencilShortSplit
import CombUnipotent.LeviExtension.PencilPlaneSign
import CombUnipotent.LeviExtension.PencilPlaneDiagonal
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # Applying Q.S swaps the two pencil coefficients -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (u v : V)
    (A : End ℂ V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V)

/-- Applying Q.S swaps the two pencil coefficients. -/
theorem pencil_column_swap {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (u v : V) (A : End ℂ V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V)
    (hf : ∀ a b : ℂ, f (a,b) = a • u + b • v) (hs : Q.S u = v) :
    ∀ a b : ℂ, Q.S (f (a,b)) = f (b,a) := by
  have hSv : Q.S v = u := by
    rw [← hs]
    exact Q.S_sq u
  intro a b
  calc
    Q.S (f (a, b)) = Q.S (a • u + b • v) := by rw [hf a b]
    _ = a • Q.S u + b • Q.S v := by rw [map_add, map_smul, map_smul]
    _ = a • v + b • u := by rw [hs, hSv]
    _ = b • u + a • v := by rw [add_comm]
    _ = f (b, a) := by rw [hf b a]

end BMSZ.Theory.LeviExtension.Effective
