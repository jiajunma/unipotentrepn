import CombUnipotent.LeviExtension.InducedLeviAdd
import CombUnipotent.LeviExtension.InducedLeviScale
import CombUnipotent.LeviExtension.InducedHomeModel
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- Extraction of a single grade is a real linear action on matrix space. -/
theorem levi_home_linear (l : κ → ℤ) (j : ℤ) : ∃ B : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ, ∀ p, B p = leviBlock l j p := by
  refine ⟨{ toFun := leviBlock l j, map_add' := levi_block_add l j, map_smul' := levi_block_scalar l j }, ?_⟩
  intro p
  rfl

end BMSZ.Theory.LeviExtension
