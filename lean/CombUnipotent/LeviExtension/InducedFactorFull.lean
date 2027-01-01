import CombUnipotent.Analysis.OpenCellCompactIwasawaFlag
import CombUnipotent.LeviExtension.InducedFactorInj
import CombUnipotent.LeviExtension.InducedFactorOnto
import CombUnipotent.LeviExtension.InducedFactorFlag
import CombUnipotent.LeviExtension.InducedFactorLeft

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.OpenCell.Compact.Iwasawa
open scoped Classical NNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- The selected compact factor induces a bijection of the full compact subgroup. -/
theorem flag_slice_bijective (R : Flag Q p K.subtype δ) (C : Set G) (hq : C ⊆ (Q : Set G)) (hu : ∀ s ∈ C, ∀ t ∈ C, s⁻¹ * t ∈ K → s = t) (hi : ∀ h : K, (h : G) ∈ Q → ∀ s ∈ C, (h : G) * s * (h : G)⁻¹ ∈ C) (q : G → G) (c : G → K) (hm : ∀ x, q x ∈ C) (he : ∀ x, q x * (c x : G) = x) (g : G) : Function.Bijective (fun k : K => c ((k : G) * g)) := by
  have hp : ∀ k : K, p (c ((k : G) * g) : G) = p ((k : G) * g) :=
    fun k => flag_slice_projection R C hq q c hm he ((k : G) * g)
  have ht : ∀ h : K, (h : G) ∈ Q → ∀ k : K,
      c (((h * k : K) : G) * g) = h * c ((k : G) * g) := by
    intro h hh k
    have hsecond := (flag_slice_left C hu hi q c hm he h hh ((k : G) * g)).2
    simpa only [Subgroup.coe_mul, mul_assoc] using hsecond
  exact ⟨flag_lift_injective R g (fun k : K => c ((k : G) * g)) hp ht,
    flag_lift_surjective R g (fun k : K => c ((k : G) * g)) hp ht⟩

end BMSZ.Theory.LeviExtension
