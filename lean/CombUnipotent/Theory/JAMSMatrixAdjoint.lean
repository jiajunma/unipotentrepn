import CombUnipotent.Theory.JAMSMatrixVelocities

/-! # Conjugation in the real velocity space -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact BMSZ.Theory.GoodOscillator
open Filter Topology

/-- Conjugation on the real velocity space of the given projection. -/
def matrixAdjoint {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M]
    (T : G →* M) (V : Submodule ℝ M)
    (hr : ∀ g, T g - T g⁻¹ ∈ V) (he : Exponentials T V)
    (g : G) (X : V) : V := ⟨_, matrix_conjugate_mem T V hr he g X⟩

end BMSZ.Theory.Paper.JAMS.Family
