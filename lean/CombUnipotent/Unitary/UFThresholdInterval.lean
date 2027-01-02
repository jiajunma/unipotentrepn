import CombUnipotent.Unitary.UFThresholdMember
import CombUnipotent.Unitary.UFThresholdLower
import CombUnipotent.Unitary.UFThresholdBelow
import CombUnipotent.Unitary.UFThresholdModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The threshold lies between the two uniform bounds. -/
theorem rayleigh_threshold_interval (T : ℕ → V →ₗ[ℝ] V) (R : ℕ → V → ℝ → Prop) (N : ℕ) (M : ℝ) (hT : ∀ i, N ≤ i → ∀ v, ‖T i v‖ ≤ M * ‖v‖) (ha : rayleighAttainable R) : -M ≤ (sInf (rayleighBounds T R)) ∧ (sInf (rayleighBounds T R)) ≤ M := by
  have hmem : M ∈ rayleighBounds T R := rayleigh_threshold_member T R N M hT
  constructor
  · refine le_csInf ⟨M, hmem⟩ ?_
    intro b hb
    exact rayleigh_threshold_lower T R N M hT ha b hb
  · exact csInf_le (rayleigh_threshold_bdd T R N M hT ha) hmem

end BMSZ.Theory.Paper.JAMS
