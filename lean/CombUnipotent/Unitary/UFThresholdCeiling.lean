import CombUnipotent.Unitary.UFThresholdMember
import CombUnipotent.Unitary.UFThresholdModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A positive error gives an eventual upper bound on all sufficiently accurate pairs. -/
theorem rayleigh_threshold_ceiling (T : ℕ → V →ₗ[ℝ] V) (R : ℕ → V → ℝ → Prop) (N : ℕ) (M : ℝ) (hT : ∀ i, N ≤ i → ∀ v, ‖T i v‖ ≤ M * ‖v‖) (ε : ℝ) (he : 0 < ε) : ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ ∀ i, m ≤ i → ∀ v, ‖v‖ = 1 → R i v δ → ⟪T i v, v⟫_ℝ ≤ (sInf (rayleighBounds T R)) + ε := by
  have hmem : M ∈ rayleighBounds T R := rayleigh_threshold_member T R N M hT
  have hne : (rayleighBounds T R).Nonempty := ⟨M, hmem⟩
  obtain ⟨b, hb, hlt⟩ := exists_lt_of_csInf_lt hne
    (lt_add_of_pos_right (sInf (rayleighBounds T R)) he)
  obtain ⟨m, δ, hδ, hbound⟩ := hb
  exact ⟨m, δ, hδ, fun i hi v hv hRv => (hbound i hi v hv hRv).trans hlt.le⟩

end BMSZ.Theory.Paper.JAMS
