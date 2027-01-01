import CombUnipotent.LeviExtension.InducedDifferenceModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix Filter
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Assemble entry limits into a limit of matrices. -/
theorem factor_entry_limit (F : ℝ → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (l : Filter ℝ) (h : ∀ a b : κ, Tendsto (fun t => F t a b) l (𝓝 (U a b))) : Tendsto F l (𝓝 U) := by
  change Tendsto (fun t a b => F t a b) l (𝓝 (fun a b => U a b))
  exact tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => h a b

end BMSZ.Theory.LeviExtension
