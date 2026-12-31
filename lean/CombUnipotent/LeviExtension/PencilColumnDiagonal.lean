import CombUnipotent.LeviExtension.PencilDoubleWitness
import CombUnipotent.LeviExtension.PencilShortSplit
import CombUnipotent.LeviExtension.PencilPlaneSign
import CombUnipotent.LeviExtension.PencilPlaneDiagonal
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # The eigenvalue conditions diagonalize the pencil column with the second coordinate negated -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (u v : V)
    (A : End ℂ V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V)

/-- The eigenvalue conditions diagonalize the pencil column with the second coordinate negated. -/
theorem pencil_column_diagonal
    (hf : ∀ a b : ℂ, f (a, b) = a • u + b • v)
    (ha : A u = u) (hb : A v = -v) :
    ∀ a b : ℂ, A (f (a, b)) = f (a, -b) := by
  intro a b
  rw [hf a b, map_add, map_smul, map_smul, ha, hb, hf a (-b), smul_neg, neg_smul]

end BMSZ.Theory.LeviExtension.Effective
