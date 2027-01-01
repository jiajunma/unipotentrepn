import CombUnipotent.Analysis.OpenCellCompactIwasawaFlag
import CombUnipotent.LeviExtension.InducedFactorUnique

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.OpenCell.Compact.Iwasawa
open scoped Classical NNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- Right compact translation changes only the compact factor. -/
theorem flag_slice_right (C : Set G) (hu : ∀ s ∈ C, ∀ t ∈ C, s⁻¹ * t ∈ K → s = t) (q : G → G) (c : G → K) (hm : ∀ x, q x ∈ C) (he : ∀ x, q x * (c x : G) = x) (k : K) (x : G) :
    q (x * (k : G)) = q x ∧ c (x * (k : G)) = c x * k := by
  refine flag_slice_unique C hu (q (x * (k : G))) (q x)
    (hm (x * (k : G))) (hm x) (c (x * (k : G))) (c x * k) ?_
  calc
    q (x * (k : G)) * (c (x * (k : G)) : G) = x * (k : G) := he _
    _ = (q x * (c x : G)) * (k : G) := by rw [he x]
    _ = q x * ((c x * k : K) : G) := by
      rw [Subgroup.coe_mul, mul_assoc]

end BMSZ.Theory.LeviExtension
