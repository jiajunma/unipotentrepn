import CombUnipotent.Analysis.OpenCellCompactIwasawaFlag
import CombUnipotent.LeviExtension.InducedFactorPreimage

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.OpenCell.Compact.Iwasawa
open scoped Classical NNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- Equivariance gives surjectivity on all compact sheets. -/
theorem flag_lift_surjective (R : Flag Q p K.subtype δ) (g : G) (T : K → K) (hp : ∀ k : K, p (T k : G) = p ((k : G) * g)) (ht : ∀ h : K, (h : G) ∈ Q → ∀ k : K, T (h * k) = h * T k) : Function.Surjective T := by
  intro y
  obtain ⟨k, hk⟩ := flag_lift_preimage R g T hp y
  refine ⟨(y * (T k)⁻¹) * k, ?_⟩
  rw [ht (y * (T k)⁻¹) hk k]
  group

end BMSZ.Theory.LeviExtension
