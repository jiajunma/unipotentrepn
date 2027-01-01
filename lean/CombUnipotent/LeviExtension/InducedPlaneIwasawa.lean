import CombUnipotent.LeviExtension.InducedPlanePointField
import CombUnipotent.LeviExtension.InducedPlanePoint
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

/-- The concrete projection tuple supplies the compact Iwasawa flag on the specified group. -/
theorem plane_iwasawa_flag (r : J →* Matrix κ κ ℂ) (E : ∀ j, Matrix κ (β j) ℂ) (he : ∀ j, Function.Injective (E j).mulVec) (hr : Continuous r) (P : Subgroup J) (hp : ∀ g, g ∈ P ↔ ∀ j, planeRange (r g * E j) = planeRange (E j)) (i : K →* J) (hi : Continuous i) (hfac : ∀ g : J, ∃ t ∈ P, ∃ k : K, g = t * i k) (δ : J → ℝ≥0) (hd : Continuous δ) (hpos : ∀ g, 0 < δ g) (hone : ∀ k, δ (i k) = 1) (hcov : ∀ t ∈ P, ∀ g, δ (t * g) = δ t * δ g) : Iwasawa.Flag P (movingFlagPoint r E) i δ := by
  refine ⟨plane_flag_continuous r E he hr, ?_, hi,
    plane_flag_surjective r E he P hp i hfac, hd, hpos, hone, hcov⟩
  intro a b
  exact plane_flag_quotient r E he P hp a b

end BMSZ.Theory.LeviExtension
