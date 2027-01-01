import CombUnipotent.LeviExtension.InducedPlaneModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix Set BMSZ.Analysis.OpenCell.Compact
open scoped Classical ComplexOrder Topology NNReal

variable {κ ι ξ J K τ : Type} [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [Group K] [TopologicalSpace K]
  {β : τ → Type} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]

/-- Moving frames depend continuously on the group element. -/
theorem plane_moving_continuous (r : J →* Matrix κ κ ℂ) (hr : Continuous r) (A : Matrix κ ι ℂ) : Continuous (fun g => r g⁻¹ * A) := by
  exact (hr.comp continuous_inv).matrix_mul continuous_const

end BMSZ.Theory.LeviExtension
