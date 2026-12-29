import CombUnipotent.Theory.JAMSMatrixBracket

/-! # Real Lie algebra of matrix velocities -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact BMSZ.Theory.GoodOscillator
open Filter Topology

/-- The Lie algebra on the original real velocity submodule. -/
def matrixRealLie {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M]
    (T : G →* M) (V : Submodule ℝ M) (hr : ∀ g, T g - T g⁻¹ ∈ V)
    (he : Exponentials T V) : LieSubalgebra ℝ M where
  toSubmodule := V
  lie_mem' {x y} hx hy := matrix_bracket_mem T V hr he ⟨x,hx⟩ ⟨y,hy⟩

/-- The commutator as a vector of the normed submodule. -/
def matrixCommutator {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M]
    (T : G →* M) (V : Submodule ℝ M) (hr : ∀ g, T g - T g⁻¹ ∈ V)
    (he : Exponentials T V) (X Y : V) : V :=
  ⟨_, matrix_bracket_mem T V hr he X Y⟩

end BMSZ.Theory.Paper.JAMS.Family
