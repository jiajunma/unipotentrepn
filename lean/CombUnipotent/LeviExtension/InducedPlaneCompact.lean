import CombUnipotent.LeviExtension.InducedPlanePointField
import CombUnipotent.LeviExtension.InducedPlaneOnto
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

/-- The tuple image is compact when the given compact group covers it. -/
theorem plane_flag_compact [CompactSpace K] (r : J →* Matrix κ κ ℂ) (E : ∀ j, Matrix κ (β j) ℂ) (he : ∀ j, Function.Injective (E j).mulVec) (hr : Continuous r) (P : Subgroup J) (hp : ∀ g, g ∈ P ↔ ∀ j, planeRange (r g * E j) = planeRange (E j)) (i : K →* J) (hi : Continuous i) (hfac : ∀ g : J, ∃ t ∈ P, ∃ k : K, g = t * i k) : CompactSpace (Set.range (movingPlanes r E)) := by
  exact Function.Surjective.compactSpace
    ((plane_flag_continuous r E he hr).comp hi)
    (plane_flag_surjective r E he P hp i hfac)

end BMSZ.Theory.LeviExtension
