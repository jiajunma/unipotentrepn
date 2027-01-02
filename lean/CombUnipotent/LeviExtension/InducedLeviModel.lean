import CombUnipotent.LeviExtension.InducedGradeTruncate
import CombUnipotent.LeviExtension.InducedGradeAdd
import CombUnipotent.LeviExtension.InducedGradeInject
import CombUnipotent.LeviExtension.InducedGradeCorner
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Read one difference of levels in matrix coordinates. -/
def leviBlock (l : κ → ℤ) (d : ℤ) (p : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  Matrix.of fun i j => if l i - l j = d then p i j else 0

/-- Preserve the two upper steps of the flag. -/
def leviSupport (l : κ → ℤ) (p : Matrix κ κ ℂ) : Prop :=
  ∀ i j, l i < l j → p i j = 0

/-- The real upper isometry equations, without a unit diagonal condition. -/
def leviParabolic (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ)
    (p : Matrix κ κ ℂ) : Prop :=
  leviSupport l p ∧ C p = p ∧ s p * p = 1

/-- A real isometry concentrated in degree zero. -/
def leviDiagonal (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ)
    (d : Matrix κ κ ℂ) : Prop :=
  radicalGrade l 0 d ∧ C d = d ∧ s d * d = 1

end BMSZ.Theory.LeviExtension
