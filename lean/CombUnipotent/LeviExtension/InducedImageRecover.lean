import CombUnipotent.LeviExtension.InducedImageReality
import CombUnipotent.LeviExtension.InducedImageComponents
import CombUnipotent.LeviExtension.InducedImageSlice
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Every upper isometry has real skew coordinates. -/
theorem radical_upper_coordinates (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hgC : ∀ d x, radicalGrade l d x → radicalGrade l d (C x)) (hgs : ∀ d x, radicalGrade l d x → radicalGrade l d (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (y : Matrix κ κ ℂ) (hy : radicalUpper l C s y)  : ∃ x u, radicalSlice l 1 C s x ∧ radicalSlice l 2 C s u ∧ y = radicalMatrix x u := by
  rcases hy with ⟨⟨x, h, hx, hh, hy⟩, hr, hi⟩
  subst y
  obtain ⟨hcx, hch⟩ := radical_upper_reality l C hc hgC x h hx hh hr
  obtain ⟨hsx, hsh⟩ := radical_upper_components l hl s hs hgs x h hx hh hi
  refine ⟨x, h - (2 : ℝ)⁻¹ • (x * x), ⟨hx, hcx, hsx⟩,
    radical_upper_corner l C s hC hS x h hx hh hcx hch hsx hsh, ?_⟩
  unfold radicalMatrix radicalCorner
  rw [sub_add_cancel]

end BMSZ.Theory.LeviExtension
