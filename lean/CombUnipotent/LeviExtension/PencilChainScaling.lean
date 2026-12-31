import CombUnipotent.LeviExtension.PencilChainDeformation
import CombUnipotent.LeviExtension.PencilChainLift

/-! # Expand the deformation and combine the two scalar multipliers -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (i : Fin n) (z : ℂ) (v : V)

/-- Expand the deformation and combine the two scalar multipliers. -/
theorem pencil_chain_scaling (i : Fin n) (z : ℂ) :
    pencilChainDeformation (V := V) i z - shift n =
      (z ^ 2 / 2) • (pencilChainLift i + pencilChainLift i.rev) := by
  simp only [pencilChainDeformation, pencilChainMatrix, smul_smul]
  have h : z ^ 2 * (1 / 2 : ℂ) = z ^ 2 / 2 := by
    ring
  rw [h]
  abel

end BMSZ.Theory.LeviExtension.Effective
