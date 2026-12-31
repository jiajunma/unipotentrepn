import CombUnipotent.LeviExtension.PencilDoubleWitness
import CombUnipotent.LeviExtension.PencilShortSplit
import CombUnipotent.LeviExtension.PencilPlaneSign
import CombUnipotent.LeviExtension.PencilPlaneDiagonal
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # Compute the two pencil pairings by linearity and the supplied cross pairing -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (u v : V)

/-- Compute the two pencil pairings by linearity and the supplied cross pairing. -/
theorem pencil_column_left (he : Q.ε = 1) (hu : Q.B u u = 0) (hv : Q.B v v = 0) (hp : Q.B u v = 1) (a b : ℂ) :
    Q.B v (a • u + b • v) = a ∧ Q.B u (a • u + b • v) = b := by
  have hvu : Q.B v u = 1 := by
    rw [Q.B_swap u v, he, hp]
    simp
  constructor
  · simp only [map_add, map_smul, hvu, hv, smul_eq_mul, mul_one, mul_zero,
      add_zero]
  · simp only [map_add, map_smul, hu, hp, smul_eq_mul, mul_zero, mul_one,
      zero_add]

end BMSZ.Theory.LeviExtension.Effective
