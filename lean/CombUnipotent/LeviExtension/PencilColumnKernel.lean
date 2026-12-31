import CombUnipotent.LeviExtension.PencilDoubleWitness
import CombUnipotent.LeviExtension.PencilShortSplit
import CombUnipotent.LeviExtension.PencilPlaneSign
import CombUnipotent.LeviExtension.PencilPlaneDiagonal
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # The zero operator at exponent one gives the bottom kernel space -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V)

/-- The zero operator at exponent one gives the bottom kernel space. -/
theorem pencil_column_kernel (a : ℂ) : Q.kernelEnd 0 1 a = ⊥ := by
  unfold ClassicalSpace.kernelEnd
  rw [pow_one, LinearMap.range_zero, inf_bot_eq]

end BMSZ.Theory.LeviExtension.Effective
