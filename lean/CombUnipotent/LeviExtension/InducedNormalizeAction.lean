import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedDeltaModel
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.LeviExtension.InducedNormalizeSection

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Classical Topology NNReal Matrix.Norms.Elementwise

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H]
  {J : Type} [Group J]

open InducedUnitary BMSZ.Orbit

/-- The same determinant normalizes the full compact action including every component. -/
theorem levi_normalized_action (L : Subgroup H) (P : Subgroup H) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (q : L × (X × Z) ≃ₜ P) (A : L → (X × Z) ≃ₗ[ℝ] (X × Z)) (K : Subgroup H) [MeasurableSpace K] (dk : Measure K) (D : Decomposition P dk) (hd : ∀ p : P, D.δ p = (leviDetFactor (A (q.symm p).1) : ℝ)) (V : Action J) (W : Action H) (S : Sections D V W) (g : H) (t : K) (y : W.V) : S.realize (W.act g y) t.val = (leviHalfFactor (A (q.symm (D.q (t.val * g))).1) : ℂ) • V.act (S.levi (D.q (t.val * g))) (S.realize y (D.κ (t.val * g)).val) := by
  rw [S.translate g t.val y]
  have h := levi_normalized_section L P X Z q A K dk D hd V W S
    (D.q (t.val * g)) (D.κ (t.val * g)).val y
  rw [D.factor (t.val * g)] at h
  exact h

end BMSZ.Theory.LeviExtension
