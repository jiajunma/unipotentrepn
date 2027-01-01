import CombUnipotent.Analysis.OpenCellCompactIwasawaFlag
import CombUnipotent.LeviExtension.InducedFactorUnique

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.OpenCell.Compact.Iwasawa
open scoped Classical NNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- Both factors under left translation by the entire intersection. -/
theorem flag_slice_left (C : Set G) (hu : ∀ s ∈ C, ∀ t ∈ C, s⁻¹ * t ∈ K → s = t) (hi : ∀ h : K, (h : G) ∈ Q → ∀ s ∈ C, (h : G) * s * (h : G)⁻¹ ∈ C) (q : G → G) (c : G → K) (hm : ∀ x, q x ∈ C) (he : ∀ x, q x * (c x : G) = x) (h : K) (hh : (h : G) ∈ Q) (x : G) : q ((h : G) * x) = (h : G) * q x * (h : G)⁻¹ ∧ c ((h : G) * x) = h * c x := by
  have hb : (h : G) * q x * (h : G)⁻¹ ∈ C := hi h hh (q x) (hm x)
  refine flag_slice_unique C hu _ _ (hm _) hb (c ((h : G) * x)) (h * c x) ?_
  calc
    q ((h : G) * x) * (c ((h : G) * x) : G) = (h : G) * x := he _
    _ = (h : G) * (q x * (c x : G)) := by rw [he x]
    _ = ((h : G) * q x * (h : G)⁻¹) * ((h * c x : K) : G) := by
      rw [Subgroup.coe_mul]
      group

end BMSZ.Theory.LeviExtension
