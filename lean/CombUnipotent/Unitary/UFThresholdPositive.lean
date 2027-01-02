import CombUnipotent.Unitary.UFThresholdMember
import CombUnipotent.Unitary.UFThresholdModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Any uniform lower witness is retained in the selected threshold. -/
theorem rayleigh_threshold_positive (T : ℕ → V →ₗ[ℝ] V) (R : ℕ → V → ℝ → Prop) (N : ℕ) (M : ℝ) (hT : ∀ i, N ≤ i → ∀ v, ‖T i v‖ ≤ M * ‖v‖) (c : ℝ) (h : ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∃ (i : ℕ) (v : V), k ≤ i ∧ ‖v‖ = 1 ∧ R i v δ ∧ c ≤ ⟪T i v, v⟫_ℝ) : c ≤ (sInf (rayleighBounds T R)) := by
  refine le_csInf ?_ ?_
  · exact ⟨M, rayleigh_threshold_member T R N M hT⟩
  · intro b hb
    rcases hb with ⟨m, δ, hδ, hb⟩
    rcases h m δ hδ with ⟨i, v, hi, hv, hRv, hci⟩
    exact le_trans hci (hb i hi v hv hRv)

end BMSZ.Theory.Paper.JAMS
