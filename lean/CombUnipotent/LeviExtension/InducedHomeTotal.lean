import CombUnipotent.LeviExtension.InducedHomeBlock
import CombUnipotent.LeviExtension.InducedHomeModel
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- Removing the diagonal then taking the skew part is continuous. -/
theorem levi_home_total (l : κ → ℤ) (s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) :
    Continuous (fun p => leviHalfSkew s (s (leviBlock l 0 p) * p)) := by
  exact (leviHalfSkew s).continuous_of_finiteDimensional.comp
    ((s.continuous_of_finiteDimensional.comp (levi_home_block l 0)).mul continuous_id)

end BMSZ.Theory.LeviExtension
