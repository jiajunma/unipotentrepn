import CombUnipotent.Unitary.UFThresholdCeiling
import CombUnipotent.Unitary.UFThresholdSelect
import CombUnipotent.Unitary.UFThresholdWeak
import CombUnipotent.Unitary.UFThresholdCentered
import CombUnipotent.Unitary.UFThresholdModel
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The upper bound and near maximizing input can be selected together. -/
theorem rayleigh_threshold_pick (T : ℕ → V →ₗ[ℝ] V) (R : ℕ → V → ℝ → Prop) (N : ℕ) (M : ℝ) (hT : ∀ i, N ≤ i → ∀ v, ‖T i v‖ ≤ M * ‖v‖) (ha : rayleighAttainable R) (hr : ∀ i v a b, a ≤ b → R i v a → R i v b) (t : ℝ) (ht : 0 < t) (hb : t * (M + |(sInf (rayleighBounds T R))|) ≤ 1 / 2) (hstab : ∀ δ : ℝ, 0 < δ → ∃ (m : ℕ) (τ : ℝ), 0 < τ ∧ ∀ i, m ≤ i → ∀ v, ‖v‖ = 1 → R i v τ → R i (rayleighUnit (rayleighStep (rayleighShift (T i) (sInf (rayleighBounds T R))) t v)) δ) (k : ℕ) (η : ℝ) (hη : 0 < η) (ε : ℝ) (he : 0 < ε) : ∃ (i : ℕ) (v : V), k ≤ i ∧ N ≤ i ∧ ‖v‖ = 1 ∧ R i v η ∧ (sInf (rayleighBounds T R)) - ε < ⟪T i v, v⟫_ℝ ∧ ⟪T i (rayleighUnit (rayleighStep (rayleighShift (T i) (sInf (rayleighBounds T R))) t v)), (rayleighUnit (rayleighStep (rayleighShift (T i) (sInf (rayleighBounds T R))) t v))⟫_ℝ ≤ (sInf (rayleighBounds T R)) + ε := by
  rcases rayleigh_threshold_ceiling T R N M hT ε he with ⟨m, δ, hδ, hceil⟩
  rcases hstab δ hδ with ⟨j, τ, hτ, hmove⟩
  rcases rayleigh_threshold_select T R N M hT ha (max (max k N) (max m j)) (min τ η) (lt_min hτ hη) ε he with ⟨i, v, hi, hv, hR, hlo⟩
  rcases max_le_iff.mp hi with ⟨hi1, hi2⟩
  rcases max_le_iff.mp hi1 with ⟨hk, hN⟩
  rcases max_le_iff.mp hi2 with ⟨hm, hj⟩
  rcases rayleigh_threshold_weak R hr i v τ η hR with ⟨hRτ, hRη⟩
  have hunit : ‖rayleighUnit (rayleighStep (rayleighShift (T i) (sInf (rayleighBounds T R))) t v)‖ = 1 :=
    rayleigh_threshold_centered T N M hT (sInf (rayleighBounds T R)) t ht hb i hN v hv
  refine ⟨i, v, hk, hN, hv, hRη, hlo, ?_⟩
  exact hceil i hm _ hunit (hmove i hj v hv hRτ)

end BMSZ.Theory.Paper.JAMS
