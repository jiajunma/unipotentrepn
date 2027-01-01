import CombUnipotent.LeviExtension.InducedRadicalBoth
import CombUnipotent.LeviExtension.InducedRadicalBase
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Matrix support in a specified difference of levels. -/
def radicalGrade (l : κ → ℤ) (d : ℤ) (x : Matrix κ κ ℂ) : Prop :=
  ∀ i j, l i - l j ≠ d → x i j = 0

/-- The real and skew conditions in a fixed degree. -/
def radicalSlice (l : κ → ℤ) (d : ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ)
    (x : Matrix κ κ ℂ) : Prop :=
  radicalGrade l d x ∧ C x = x ∧ s x = -x

/-- The half commutator in the defining representation. -/
def radicalBracket (x y : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  (2 : ℝ)⁻¹ • (x * y - y * x)

/-- The corner block including the quadratic correction. -/
def radicalCorner (x u : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  u + (2 : ℝ)⁻¹ • (x * x)

/-- The polynomial matrix of a degree one and a degree two coordinate. -/
def radicalMatrix (x u : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  1 + (x + radicalCorner x u)

/-- The correction as a map to the actual corner subspace. -/
def radicalCorrection (X Z : Submodule ℝ (Matrix κ κ ℂ))
    (h : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (x y : X) : Z :=
  ⟨radicalBracket x.val y.val, h x y⟩

end BMSZ.Theory.LeviExtension
