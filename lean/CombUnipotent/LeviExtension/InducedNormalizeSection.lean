import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedDeltaModel
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.LeviExtension.InducedNormalizeRoot

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Classical Topology NNReal Matrix.Norms.Elementwise

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H]
  {J : Type} [Group J]

open InducedUnitary BMSZ.Orbit

/-- The prescribed section at a parabolic translate has the forward half factor. -/
theorem levi_normalized_section
    (L : Subgroup H) (P : Subgroup H) (X Z : Submodule ℝ (Matrix κ κ ℂ))
    (q : L × (X × Z) ≃ₜ P) (A : L → (X × Z) ≃ₗ[ℝ] (X × Z))
    (K : Subgroup H) [MeasurableSpace K] (dk : Measure K)
    (D : Decomposition P dk)
    (hd : ∀ p : P, D.δ p = (leviDetFactor (A (q.symm p).1) : ℝ))
    (V : Action J) (W : Action H) (S : Sections D V W)
    (p : P) (a : H) (y : W.V) :
    S.realize y (p.val * a) =
      (leviHalfFactor (A (q.symm p).1) : ℂ) • V.act (S.levi p) (S.realize y a) := by
  rw [S.covariance p a y, (levi_normalized_root L P X Z q A K dk D hd p).1]

end BMSZ.Theory.LeviExtension
