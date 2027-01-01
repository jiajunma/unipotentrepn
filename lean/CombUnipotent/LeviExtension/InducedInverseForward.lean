import CombUnipotent.LeviExtension.InducedInverseCombine
import CombUnipotent.LeviExtension.InducedDifferenceModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix Filter
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Entry derivatives give continuity at zero. -/
theorem factor_forward_continuous (F : ℝ → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (hF : ∀ a b : κ, HasDerivAt (fun t : ℝ => F t a b) (U a b) 0) : ContinuousAt F 0 := by
  refine factor_entry_limit F (F 0) (𝓝 0) ?_
  intro a b
  exact (hF a b).continuousAt.tendsto

end BMSZ.Theory.LeviExtension
