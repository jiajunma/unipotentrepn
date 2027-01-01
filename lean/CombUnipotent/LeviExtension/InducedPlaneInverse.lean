import CombUnipotent.LeviExtension.InducedPlaneUnit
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

/-- Inversion is continuous at the Gram matrix of any independent frame. -/
theorem plane_gram_inverse_continuous_at (A : Matrix κ ι ℂ) (ha : Function.Injective A.mulVec) :
    ContinuousAt Inv.inv (Aᴴ * A) := by
  apply continuousAt_matrix_inv
  exact (differentiableAt_inverse (𝕜 := ℝ) (x := (Aᴴ * A).det) (plane_gram_unit A ha)).continuousAt

end BMSZ.Theory.LeviExtension
