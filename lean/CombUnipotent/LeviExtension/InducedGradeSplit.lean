import CombUnipotent.LeviExtension.InducedGradeDisjoint
import CombUnipotent.LeviExtension.InducedGradeSub
import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The two positive coordinates have unique sum. -/
theorem radical_grade_unique (l : κ → ℤ) (x u y v : Matrix κ κ ℂ) (hx : radicalGrade l 1 x) (hu : radicalGrade l 2 u) (hy : radicalGrade l 1 y) (hv : radicalGrade l 2 v) (he : x + u = y + v) : x = y ∧ u = v := by
  have hsub : x - y = v - u := by
    rw [sub_eq_sub_iff_add_eq_add, he]
    ac_rfl
  have hsub1 : radicalGrade l 1 (x - y) :=
    radical_grade_sub l 1 x y hx hy
  have hsub2 : radicalGrade l 2 (x - y) := by
    rw [hsub]
    exact radical_grade_sub l 2 v u hv hu
  have hxy : x = y :=
    sub_eq_zero.mp (radical_grade_disjoint l (x - y) hsub1 hsub2)
  refine ⟨hxy, ?_⟩
  have he' : x + u = x + v := by
    calc
      x + u = y + v := he
      _ = x + v := by rw [← hxy]
  exact add_left_cancel he'

end BMSZ.Theory.LeviExtension
