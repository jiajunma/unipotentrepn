import CombUnipotent.Unitary.UFThresholdBelow
import CombUnipotent.Unitary.UFThresholdModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Every cutoff and positive tolerance allow an expectation near the threshold from below. -/
theorem rayleigh_threshold_select (T : ℕ → V →ₗ[ℝ] V) (R : ℕ → V → ℝ → Prop) (N : ℕ) (M : ℝ) (hT : ∀ i, N ≤ i → ∀ v, ‖T i v‖ ≤ M * ‖v‖) (ha : rayleighAttainable R) (k : ℕ) (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (he : 0 < ε) : ∃ (i : ℕ) (v : V), k ≤ i ∧ ‖v‖ = 1 ∧ R i v δ ∧ (sInf (rayleighBounds T R)) - ε < ⟪T i v, v⟫_ℝ := by
  classical
  by_contra h
  have hmem : sInf (rayleighBounds T R) - ε ∈ rayleighBounds T R := by
    refine ⟨k, δ, hδ, ?_⟩
    intro i hi v hv hR
    apply le_of_not_gt
    intro hlt
    exact h ⟨i, v, hi, hv, hR, hlt⟩
  have hle := csInf_le (rayleigh_threshold_bdd T R N M hT ha) hmem
  linarith

end BMSZ.Theory.Paper.JAMS
