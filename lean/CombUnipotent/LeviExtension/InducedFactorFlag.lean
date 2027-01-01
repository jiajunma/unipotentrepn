import CombUnipotent.Analysis.OpenCellCompactIwasawaFlag

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.OpenCell.Compact.Iwasawa
open scoped Classical NNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- The compact factor represents the same flag. -/
theorem flag_slice_projection (R : Flag Q p K.subtype δ) (C : Set G) (hq : C ⊆ (Q : Set G)) (q : G → G) (c : G → K) (hm : ∀ x, q x ∈ C) (he : ∀ x, q x * (c x : G) = x) (x : G) : p (c x : G) = p x := by
  have hx : x * (c x : G)⁻¹ = q x := by
    calc
      x * (c x : G)⁻¹ = (q x * (c x : G)) * (c x : G)⁻¹ := by rw [he x]
      _ = q x := by group
  have hmem : x * (c x : G)⁻¹ ∈ Q := by
    rw [hx]
    exact hq (hm x)
  exact ((R.quotient x (c x : G)).mpr hmem).symm

end BMSZ.Theory.LeviExtension
