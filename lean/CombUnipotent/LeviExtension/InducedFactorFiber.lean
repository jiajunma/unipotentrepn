import CombUnipotent.Analysis.OpenCellCompactIwasawaFlag

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.OpenCell.Compact.Iwasawa
open scoped Classical NNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- Two compact lifts of a flag differ by the full intersection. -/
theorem flag_fibre_equation (R : Flag Q p K.subtype δ) (u v : K) (e : p (u : G) = p (v : G)) : ((u * v⁻¹ : K) : G) ∈ Q := by exact (R.quotient _ _).mp e

end BMSZ.Theory.LeviExtension
