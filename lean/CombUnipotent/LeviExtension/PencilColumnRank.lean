import CombUnipotent.LeviExtension.PencilColumnKernel
import CombUnipotent.LeviExtension.PencilDoubleWitness
import CombUnipotent.LeviExtension.PencilShortSplit
import CombUnipotent.LeviExtension.PencilPlaneSign
import CombUnipotent.LeviExtension.PencilPlaneDiagonal
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # The zero-pencil boundary formula computes the desired rank -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V)

/-- The zero-pencil boundary formula computes the desired rank. -/
theorem pencil_column_rank (Q : ClassicalSpace V) (a : ℂ) : finrank ℂ (Q.kernelEndPiece (0 : End ℂ V) 0 a) = finrank ℂ (Q.S.eigenspace a) := by
  have h := Q.kernelEndPiece_add_finrank (0 : End ℂ V) 0 a
  have h1 : Q.kernelEnd (0 : End ℂ V) (0 + 1) a = ⊥ := by
    change (LinearMap.ker (0 : End ℂ V) ⊓ Q.S.eigenspace a) ⊓
      LinearMap.range ((0 : End ℂ V) ^ (1 : ℕ)) = ⊥
    simp [LinearMap.ker_zero]
  have h0 : Q.kernelEnd (0 : End ℂ V) 0 a = Q.S.eigenspace a := by
    rw [Q.kernelEnd_zero, LinearMap.ker_zero, top_inf_eq]
  have hr1 : finrank ℂ (Q.kernelEnd (0 : End ℂ V) (0 + 1) a) = 0 := by
    rw [h1, finrank_bot]
  have hr0 : finrank ℂ (Q.kernelEnd (0 : End ℂ V) 0 a) =
      finrank ℂ (Q.S.eigenspace a) := by
    rw [h0]
  rw [hr1, add_zero, hr0] at h
  exact h

end BMSZ.Theory.LeviExtension.Effective
