import CombUnipotent.Theory.JAMSMatrixAdjoint

/-! # The real tangent is closed under the matrix bracket -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact BMSZ.Theory.GoodOscillator
open Filter Topology

theorem matrix_adjoint_one {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M :
    Type} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (T : G →* M) (V : Submodule ℝ
    M) (hr : ∀ g, T g - T g⁻¹ ∈ V) (he : Exponentials T V) (X : V) :
    matrixAdjoint T V hr he 1 X = X := by
  apply Subtype.ext
  simp [matrixAdjoint]

theorem matrix_bracket_mem {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M :
    Type} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (T : G →* M) (V : Submodule ℝ
    M) (hr : ∀ g, T g - T g⁻¹ ∈ V) (he : Exponentials T V) (X Y : V) :
    X.val * Y.val - Y.val * X.val ∈ V := by
  obtain ⟨c, hc, hx⟩ := matrix_velocity_lift T V he X
  exact V.isClosed_of_finiteDimensional.mem_of_tendsto
    (matrix_adjoint_ambient T hc hx Y.val).tendsto_slope_zero
    (Filter.Eventually.of_forall fun t ↦ V.smul_mem _
      (V.sub_mem (matrix_conjugate_mem T V hr he (c (0 + t)) Y)
        (matrix_conjugate_mem T V hr he (c 0) Y)))

end BMSZ.Theory.Paper.JAMS.Family
