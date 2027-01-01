import CombUnipotent.LeviExtension.InducedDifferenceModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix Filter
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Take an entry of a matrix limit. -/
theorem factor_limit_entry (F : ℝ → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (l : Filter ℝ) (h : Tendsto F l (𝓝 U)) (a b : κ) : Tendsto (fun t => F t a b) l (𝓝 (U a b)) := by
  change Tendsto (fun t a b => F t a b) l (𝓝 (fun a b => U a b)) at h
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h a) b

end BMSZ.Theory.LeviExtension
