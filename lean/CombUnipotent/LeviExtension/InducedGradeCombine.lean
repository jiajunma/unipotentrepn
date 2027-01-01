import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The quadratic terms give precisely the half commutator. -/
theorem radical_corner_combine (x u y v : Matrix κ κ ℂ)  : radicalCorner x u + radicalCorner y v + x * y = radicalCorner (x + y) (u + radicalBracket x y + v) := by
  simp only [radicalCorner, radicalBracket, add_mul, mul_add, smul_add, smul_sub]
  module

end BMSZ.Theory.LeviExtension
