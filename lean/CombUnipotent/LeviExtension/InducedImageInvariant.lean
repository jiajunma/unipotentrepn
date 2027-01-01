import CombUnipotent.LeviExtension.InducedImageRange
import CombUnipotent.LeviExtension.InducedGradeClosed
import CombUnipotent.LeviExtension.InducedImageMapLeft
import CombUnipotent.LeviExtension.InducedImageMapRight
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Every real upper isometry fixes the pushed measure on both sides. -/
theorem radical_upper_invariant (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hgC : ∀ d x, radicalGrade l d x → radicalGrade l d (C x)) (hgs : ∀ d x, radicalGrade l d x → radicalGrade l d (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x) (hZ : ∀ z, z ∈ Z ↔ radicalSlice l 2 C s z) [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace (Matrix κ κ ℂ)] [BorelSpace (Matrix κ κ ℂ)] (μ : Measure X) [SFinite μ] [μ.IsAddLeftInvariant] (ν : Measure Z) [SFinite ν] [ν.IsAddLeftInvariant] (y : Matrix κ κ ℂ) (hy : radicalUpper l C s y)  : ((μ.prod ν).map (radicalChart X Z)).map (fun z => y * z) = ((μ.prod ν).map (radicalChart X Z)) ∧ ((μ.prod ν).map (radicalChart X Z)).map (fun z => z * y) = ((μ.prod ν).map (radicalChart X Z)) := by
  rcases (radical_upper_range l hl C s hc hs hgC hgs hC hS X Z hX hZ y).mp hy with ⟨a, ha⟩
  subst y
  have hu : ∀ x : X, radicalSlice l 1 C s x.val := fun x => (hX _).mp x.property
  have hp := radical_slice_correction l C s hC hS X Z hu (fun z => (hZ z).mpr)
  have hx : ∀ x : X, radicalGrade l 1 x.val := fun x => (hu x).1
  have hz : ∀ z : Z, radicalGrade l 2 z.val := fun z => ((hZ _).mp z.property).1
  exact ⟨radical_chart_map_left l hl X Z hp hx hz μ ν a,
    radical_chart_map_right l hl X Z hp hx hz μ ν a⟩

end BMSZ.Theory.LeviExtension
