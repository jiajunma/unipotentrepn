import CombUnipotent.Analysis.OpenCellCompactIwasawaFlag
import CombUnipotent.LeviExtension.InducedFactorExist

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.OpenCell.Compact.Iwasawa
open scoped Classical NNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- Simultaneous choice of factors over the entire group. -/
theorem flag_slice_choose (R : Flag Q p K.subtype δ) (C : Set G) (hC : ∀ a : Q, ∃ s ∈ C, ∃ h : K, (h : G) ∈ Q ∧ s * (h : G) = (a : G)) : ∃ q : G → G, ∃ c : G → K, (∀ x, q x ∈ C) ∧ ∀ x, q x * (c x : G) = x := by
  classical
  choose q hq using fun x => flag_slice_exists R C hC x
  choose c hc using fun x => (hq x).2
  exact ⟨q, c, fun x => (hq x).1, hc⟩

end BMSZ.Theory.LeviExtension
