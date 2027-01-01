import CombUnipotent.Analysis.OpenCellCompactIwasawaFlag

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.OpenCell.Compact.Iwasawa
open scoped Classical NNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- The flag relation is invariant under common right translation. -/
theorem flag_right_translate (R : Flag Q p K.subtype δ) (a b : G) (e : p a = p b) (g : G) :
    p (a * g) = p (b * g) := by
  apply (R.quotient (a * g) (b * g)).mpr
  have h : a * b⁻¹ ∈ Q := (R.quotient a b).mp e
  rw [show a * g * (b * g)⁻¹ = a * b⁻¹ by group]
  exact h

end BMSZ.Theory.LeviExtension
