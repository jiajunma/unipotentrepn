import CombUnipotent.LeviExtension.InducedPlanePoint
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

/-- A factorization gives the same flag point as its compact representative. -/
theorem plane_flag_factor (r : J →* Matrix κ κ ℂ) (E : ∀ j, Matrix κ (β j) ℂ) (he : ∀ j, Function.Injective (E j).mulVec) (P : Subgroup J) (hp : ∀ g, g ∈ P ↔ ∀ j, planeRange (r g * E j) = planeRange (E j)) (i : K →* J) (t : J) (ht : t ∈ P) (k : K) :
    movingFlagPoint r E (t * i k) = movingFlagPoint r E (i k) := by
  apply (plane_flag_quotient r E he P hp (t * i k) (i k)).2
  rw [mul_inv_cancel_right]
  exact ht

end BMSZ.Theory.LeviExtension
