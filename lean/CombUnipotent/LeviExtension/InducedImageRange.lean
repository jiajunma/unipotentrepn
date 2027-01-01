import CombUnipotent.LeviExtension.InducedImageRecover
import CombUnipotent.LeviExtension.InducedImageMember
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The image of the skew chart is exactly the upper isometry locus. -/
theorem radical_upper_range (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hgC : ∀ d x, radicalGrade l d x → radicalGrade l d (C x)) (hgs : ∀ d x, radicalGrade l d x → radicalGrade l d (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x) (hZ : ∀ z, z ∈ Z ↔ radicalSlice l 2 C s z) (y : Matrix κ κ ℂ) : radicalUpper l C s y ↔ y ∈ Set.range (radicalChart X Z) := by
  constructor
  · intro hy
    obtain ⟨x, u, hx, hu, he⟩ :=
      radical_upper_coordinates l hl C s hc hs hgC hgs hC hS y hy
    exact ⟨⟨⟨x, (hX x).mpr hx⟩, ⟨u, (hZ u).mpr hu⟩⟩, he.symm⟩
  · rintro ⟨a, rfl⟩
    exact radical_upper_of_coordinates l hl C s hc hs hC hS a.1.val a.2.val
      ((hX a.1.val).mp a.1.property) ((hZ a.2.val).mp a.2.property)

end BMSZ.Theory.LeviExtension
