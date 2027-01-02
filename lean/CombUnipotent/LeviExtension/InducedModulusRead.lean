import CombUnipotent.LeviExtension.InducedGradeModel
import CombUnipotent.LeviExtension.InducedDeltaModel
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Subgroup

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Classical Topology NNReal Matrix.Norms.Elementwise

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H]

/-- The first chart coordinate is independent of the chosen description of the point. -/
theorem levi_modulus_read (L : Subgroup H) (P : Subgroup H) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (q : L × (X × Z) ≃ₜ P) (p : P) (t : L) (a : X × Z) (he : p = q (t,a)) : (q.symm p).1 = t := by
  rw [he, q.symm_apply_apply]

end BMSZ.Theory.LeviExtension
