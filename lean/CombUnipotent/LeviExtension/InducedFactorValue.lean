import CombUnipotent.Analysis.OpenCellCompactIwasawaFlag

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.OpenCell.Compact.Iwasawa
open scoped Classical NNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- The multiplier only depends on the parabolic factor. -/
theorem flag_slice_modulus (R : Flag Q p K.subtype δ) (C : Set G) (hq : C ⊆ (Q : Set G)) (q : G → G) (c : G → K) (hm : ∀ x, q x ∈ C) (he : ∀ x, q x * (c x : G) = x) (x : G) : δ (q x) = δ x := by
  have hmul : δ (q x * (c x : G)) = δ (q x) := by
    have hcov : δ (q x * (c x : G)) = δ (q x) * δ (c x : G) :=
      R.covariant (q x) (hq (hm x)) (c x : G)
    have hone : δ (c x : G) = 1 := R.one (c x)
    rw [hcov, hone, mul_one]
  calc
    δ (q x) = δ (q x * (c x : G)) := hmul.symm
    _ = δ x := congrArg δ (he x)

end BMSZ.Theory.LeviExtension
