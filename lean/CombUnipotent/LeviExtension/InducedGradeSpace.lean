import CombUnipotent.LeviExtension.InducedGradeZero
import CombUnipotent.LeviExtension.InducedGradeAdd
import CombUnipotent.LeviExtension.InducedGradeScale
import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The real skew conditions define a submodule in each degree. -/
theorem radical_slice_submodule (l : κ → ℤ) (d : ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ)  : ∃ X : Submodule ℝ (Matrix κ κ ℂ), ∀ x, x ∈ X ↔ radicalSlice l d C s x := by
  have h0 : radicalSlice l d C s 0 := by
    refine ⟨radical_grade_zero l d, ?_, ?_⟩
    · rw [map_zero]
    · rw [map_zero, neg_zero]
  have hadd : ∀ {x y : Matrix κ κ ℂ}, radicalSlice l d C s x → radicalSlice l d C s y →
      radicalSlice l d C s (x + y) := by
    intro x y hx hy
    refine ⟨radical_grade_add l d x y hx.1 hy.1, ?_, ?_⟩
    · rw [map_add, hx.2.1, hy.2.1]
    · rw [map_add, hx.2.2, hy.2.2, neg_add]
  have hs : ∀ (a : ℝ) {x : Matrix κ κ ℂ}, radicalSlice l d C s x →
      radicalSlice l d C s (a • x) := by
    intro a x hx
    refine ⟨radical_grade_smul l d x hx.1 a, ?_, ?_⟩
    · rw [map_smul, hx.2.1]
    · rw [map_smul, hx.2.2, smul_neg]
  exact ⟨{ carrier := {x | radicalSlice l d C s x}, zero_mem' := h0, add_mem' := hadd, smul_mem' := hs }, fun x => Iff.rfl⟩

end BMSZ.Theory.LeviExtension
