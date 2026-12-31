import CombUnipotent.LeviExtension.PencilStringRealization

/-! # The n = 0 pairing reduces to its unique summand -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (A : End ℂ V)

/-- The n = 0 pairing reduces to its unique summand. -/
theorem pencil_column_ambient (x y : Fin 1 → V) : (space Q 0).B x y = Q.B (x 0) (y 0) := by
  change StringSpace.pairing Q 0 x y = Q.B (x 0) (y 0)
  rw [StringSpace.pairing_apply]
  have hs : (Finset.univ : Finset (Fin (0 + 1))) = {0} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    omega
  rw [hs, Finset.sum_singleton]
  have hr : (0 : Fin (0 + 1)).rev = 0 := by
    omega
  rw [hr]
  simp [StringSpace.weight]

end BMSZ.Theory.LeviExtension.Effective
