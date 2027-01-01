import CombUnipotent.LeviExtension.InducedPlaneRepresent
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

/-- The compact representatives cover the full image. -/
theorem plane_flag_surjective (r : J →* Matrix κ κ ℂ) (E : ∀ j, Matrix κ (β j) ℂ) (he : ∀ j, Function.Injective (E j).mulVec) (P : Subgroup J) (hp : ∀ g, g ∈ P ↔ ∀ j, planeRange (r g * E j) = planeRange (E j)) (i : K →* J) (hfac : ∀ g : J, ∃ t ∈ P, ∃ k : K, g = t * i k)  : Function.Surjective (movingFlagPoint r E ∘ i) := by
  intro y
  rcases y.2 with ⟨g, hg⟩
  obtain ⟨t, ht, k, hk⟩ := hfac g
  refine ⟨k, ?_⟩
  change movingFlagPoint r E (i k) = y
  calc
    movingFlagPoint r E (i k) = movingFlagPoint r E (t * i k) :=
      (plane_flag_factor r E he P hp i t ht k).symm
    _ = movingFlagPoint r E g := by rw [← hk]
    _ = y := by
      apply Subtype.ext
      exact hg

end BMSZ.Theory.LeviExtension
