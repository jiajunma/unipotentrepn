import CombUnipotent.LeviExtension.InducedPlaneInverse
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

/-- The Gram projection of an independent family of frames is continuous. -/
theorem plane_projection_continuous (D : J → Matrix κ ι ℂ) (hd : Continuous D)
    (hf : ∀ g, Function.Injective (D g).mulVec) :
    Continuous (fun g => planeProject (D g)) := by
  unfold planeProject
  refine (hd.matrix_mul ?_).matrix_mul hd.matrix_conjTranspose
  rw [continuous_iff_continuousAt]
  intro g
  have hg : ContinuousAt (fun x => (D x)ᴴ * D x) g :=
    (hd.matrix_conjTranspose.matrix_mul hd).continuousAt
  exact (plane_gram_inverse_continuous_at (D g) (hf g)).comp_of_eq hg rfl

end BMSZ.Theory.LeviExtension
