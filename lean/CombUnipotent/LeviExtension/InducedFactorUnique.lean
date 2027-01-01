import CombUnipotent.Analysis.OpenCellCompactIwasawaFlag
import CombUnipotent.LeviExtension.InducedFactorRatio

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.OpenCell.Compact.Iwasawa
open scoped Classical NNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- Both compact and parabolic factors are unique. -/
theorem flag_slice_unique (C : Set G) (hu : ∀ s ∈ C, ∀ t ∈ C, s⁻¹ * t ∈ K → s = t) (a b : G) (ha : a ∈ C) (hb : b ∈ C) (k l : K) (e : a * (k : G) = b * (l : G)) : a = b ∧ k = l := by
  have hab : a = b := hu a ha b hb (flag_slice_ratio a b k l e)
  subst b
  refine ⟨rfl, ?_⟩
  apply Subtype.ext
  exact mul_left_cancel e

end BMSZ.Theory.LeviExtension
