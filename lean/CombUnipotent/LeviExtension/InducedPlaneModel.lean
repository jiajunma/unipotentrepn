import CombUnipotent.LeviExtension.InducedInverseInverseOne
import CombUnipotent.Analysis.OpenCellCompactIwasawaFlag
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix Set BMSZ.Analysis.OpenCell.Compact
open scoped Classical ComplexOrder Topology NNReal

variable {κ ι ξ J K τ : Type} [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [Group K] [TopologicalSpace K]
  {β : τ → Type} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]

/-- The column range of a rectangular frame. -/
def planeRange (A : Matrix κ ι ℂ) : Set (κ → ℂ) :=
  Set.range A.mulVec

/-- The Gram projection of an independent complex frame. -/
def planeProject (A : Matrix κ ι ℂ) : Matrix κ κ ℂ :=
  A * (Aᴴ * A)⁻¹ * Aᴴ

/-- The actual tuple for the inverse action on the moving planes. -/
def movingPlanes (r : J →* Matrix κ κ ℂ) (E : ∀ j, Matrix κ (β j) ℂ)
    (g : J) : τ → Matrix κ κ ℂ :=
  fun j => planeProject (r g⁻¹ * E j)

/-- The projection to the image of the tuple of moving planes. -/
def movingFlagPoint (r : J →* Matrix κ κ ℂ) (E : ∀ j, Matrix κ (β j) ℂ) :
    J → Set.range (movingPlanes r E) :=
  Set.rangeFactorization (movingPlanes r E)

end BMSZ.Theory.LeviExtension
