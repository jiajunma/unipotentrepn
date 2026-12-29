import CombUnipotent.Theory.JAMSAction

/-! # Real paths determining the action of the complexified Lie algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis

variable {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {f : Family}

/-- Derivatives of the actual matrix paths at the identity. -/
def directions (m : G → Mat n) : Set (Mat n) :=
  {a | ∃ c : ℝ → G, OpenCell.Compact.Direction c ∧
    ∀ i j, HasDerivAt (fun t ↦ m (c t) i j) (a i j) 0}

/-- The infinitesimal transformations of the underlying representation. -/
def linearGenerator (X : Action G) (d : f.U n →ₐ[ℂ] Module.End ℂ X.V) :
    f.Lie n →ₗ[ℂ] Module.End ℂ X.V :=
  d.toLinearMap.comp (ι ℂ).toLinearMap

/-- The directions span the complex Lie model in the given matrix coordinates. -/
def spansLie (f : Family) (m : G → Mat n) : Prop :=
  Submodule.span ℂ {x : f.Lie n | x.val ∈ directions m} = ⊤

end BMSZ.Theory.Paper.JAMS.Family
