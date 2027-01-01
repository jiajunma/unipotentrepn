import CombUnipotent.Analysis.OpenCellCompactIwasawaFlag

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.OpenCell.Compact.Iwasawa
open scoped Classical NNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- The ratio of two candidate factors belongs to the compact subgroup. -/
theorem flag_slice_ratio (a b : G) (k l : K) (e : a * (k : G) = b * (l : G)) : a⁻¹ * b ∈ K := by
  have hb : b = a * (k : G) * ((l : G))⁻¹ := by
    calc
      b = b * (l : G) * ((l : G))⁻¹ := by group
      _ = a * (k : G) * ((l : G))⁻¹ := by rw [e]
  have h : a⁻¹ * b = (k : G) * ((l : G))⁻¹ := by
    rw [hb]
    group
  rw [h]
  exact K.mul_mem k.property (K.inv_mem l.property)

end BMSZ.Theory.LeviExtension
