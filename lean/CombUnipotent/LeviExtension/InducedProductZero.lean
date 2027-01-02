import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace E]
  [AddCommGroup E] [Module ℝ E]

/-- The skew correction at a zero second input is zero. -/
theorem levi_product_zero (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (x : X) :
    radicalCorrection X Z hp x 0 = 0 := by
  apply Subtype.ext
  change radicalBracket x.val 0 = 0
  simp only [radicalBracket, mul_zero, zero_mul, sub_zero, smul_zero]

end BMSZ.Theory.LeviExtension
