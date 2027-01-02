import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedDeltaModel
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.LeviExtension.InducedDeltaValue
import Mathlib.Analysis.Matrix.MeasurableSpace

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Classical Topology NNReal Matrix.Norms.Elementwise

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H]
  {J : Type} [Group J]

open InducedUnitary BMSZ.Orbit

/-- The real parabolic modulus is the absolute value of the chart determinant. -/
theorem levi_normalized_det (L : Subgroup H) (P : Subgroup H) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (q : L × (X × Z) ≃ₜ P) (A : L → (X × Z) ≃ₗ[ℝ] (X × Z)) (K : Subgroup H) [MeasurableSpace K] (dk : Measure K) (D : Decomposition P dk) (hd : ∀ p : P, D.δ p = (leviDetFactor (A (q.symm p).1) : ℝ)) (p : P) : D.δ p = |LinearMap.det (A (q.symm p).1).toLinearMap| := by
  exact (hd p).trans (levi_det_value (A (q.symm p).1))

end BMSZ.Theory.LeviExtension
