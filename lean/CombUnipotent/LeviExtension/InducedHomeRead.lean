import CombUnipotent.LeviExtension.InducedHomeBlock
import CombUnipotent.LeviExtension.InducedHomeTotal
import CombUnipotent.LeviExtension.InducedHomeModel
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- Each coordinate reading is continuous on the full matrix space. -/
theorem levi_home_read (l : κ → ℤ) (s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (j : ℤ) :
    Continuous (fun p => leviBlock l j (leviHalfSkew s (s (leviBlock l 0 p) * p))) := by
  exact (levi_home_block l j).comp (levi_home_total l s)

end BMSZ.Theory.LeviExtension
