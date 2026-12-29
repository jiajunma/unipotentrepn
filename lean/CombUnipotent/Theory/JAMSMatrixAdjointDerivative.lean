import CombUnipotent.Theory.JAMSMatrixRealLie

/-! # The derivative within the real matrix submodule -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact BMSZ.Theory.GoodOscillator
open Filter Topology

theorem matrix_adjoint_derivative {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (T : G →* M) (V :
    Submodule ℝ M) (hr : ∀ g, T g - T g⁻¹ ∈ V) (he : Exponentials T V) {c : ℝ → G} (hc : Direction
    c) {X : V} (hx : HasDerivAt (T ∘ c) X.val 0) (Y : V) :
    HasDerivAt (fun t ↦ matrixAdjoint T V hr he (c t) Y) (matrixCommutator T V hr he X Y) 0 := by
  have hd : HasDerivAt (fun t ↦ (matrixAdjoint T V hr he (c t) Y).val) (X.val * Y.val - Y.val * X.val) 0 :=
    matrix_adjoint_ambient T hc hx Y.val
  obtain ⟨p, hp⟩ := Cayley.projection V
  have h := p.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  rw [show X.val * Y.val - Y.val * X.val = (matrixCommutator T V hr he X Y).val from rfl] at h
  simpa only [Function.comp_def, hp] using! h

end BMSZ.Theory.Paper.JAMS.Family
