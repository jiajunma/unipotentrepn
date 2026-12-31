import CombUnipotent.LeviExtension.PencilChainDiagonal
import CombUnipotent.LeviExtension.PencilChainDeformation
import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # Specialize the diagonal formula at the last index and move the scalar outside the slot -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    {n : ℕ} (i : Fin (n+1)) (z : ℂ) (Q : ClassicalSpace V)

/-- Specialize the diagonal formula at the last index and move the scalar outside the slot. -/
theorem pencil_block_center (u : V) : diag Q (n + 1) (slot (Fin.last (n + 1)) u) = ((-1 : ℂ) ^ (n + 1)) • slot (Fin.last (n + 1)) (Q.S u) := by
  simpa [Fin.last, map_smul] using
    (pencil_chain_diagonal (n := n + 1) Q (Fin.last (n + 1)) u)

end BMSZ.Theory.LeviExtension.Effective
