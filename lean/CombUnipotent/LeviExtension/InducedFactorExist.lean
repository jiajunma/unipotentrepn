import CombUnipotent.Analysis.OpenCellCompactIwasawaFlag

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.OpenCell.Compact.Iwasawa
open scoped Classical NNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- Factorization with the parabolic factor in the selected slice. -/
theorem flag_slice_exists (R : Flag Q p K.subtype δ) (C : Set G) (hC : ∀ a : Q, ∃ s ∈ C, ∃ h : K, (h : G) ∈ Q ∧ s * (h : G) = (a : G)) (x : G) : ∃ a ∈ C, ∃ k : K, a * (k : G) = x := by
  rcases R.decompose x with ⟨t, k, hx, hδ⟩
  rcases hC t with ⟨s, hs, h, hh, hsh⟩
  refine ⟨s, hs, h * k, ?_⟩
  rw [Subgroup.coe_mul, ← mul_assoc, hsh]
  exact hx.symm

end BMSZ.Theory.LeviExtension
