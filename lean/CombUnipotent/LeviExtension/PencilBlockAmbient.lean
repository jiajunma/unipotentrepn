import CombUnipotent.LeviExtension.PencilBlockSpan
import CombUnipotent.LeviExtension.PencilChainFormula
import CombUnipotent.LeviExtension.PencilStringAmbient
import CombUnipotent.LeviExtension.PencilBlockMatrix
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # The ambient span criterion applies to the top slot -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    {n : ℕ} (i : Fin (n+1)) (z : ℂ)

/-- The ambient span criterion applies to the top slot. -/
theorem pencil_block_ambient (hi : i.val ≤ i.rev.val + 1) (hj : i.rev.val ≤ i.val + 1) (hz : z ≠ 0) : Function.Surjective (pencilBlockMatrix (pencilChainDeformation i z) (slot (Fin.last (n+1)) (V := V)) n z) := by
  refine pencil_block_span (pencilChainDeformation i z)
    (slot (Fin.last (n + 1)) (V := V)) n z hz ?_ ?_
  · intro u
    simpa using pencil_chain_formula (n := n + 1) i z u hi hj
  · intro H hsH htH
    exact pencil_string_ambient (n := n + 1) i z H hsH htH

end BMSZ.Theory.LeviExtension.Effective
