import CombUnipotent.Unitary.UFThresholdPick
import CombUnipotent.Unitary.UFThresholdResidual
import CombUnipotent.Unitary.UFThresholdDifference
import CombUnipotent.Unitary.UFThresholdModel
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A stable family of old errors extends to one more real approximate eigenvalue. -/
theorem rayleigh_threshold_extend (T : ℕ → V →ₗ[ℝ] V) (R : ℕ → V → ℝ → Prop) (N : ℕ) (M : ℝ) (hT : ∀ i, N ≤ i → ∀ v, ‖T i v‖ ≤ M * ‖v‖) (ha : rayleighAttainable R) (hr : ∀ i v a b, a ≤ b → R i v a → R i v b) (t : ℝ) (ht : 0 < t) (hb : t * (M + |(sInf (rayleighBounds T R))|) ≤ 1 / 2) (hstab : ∀ δ : ℝ, 0 < δ → ∃ (m : ℕ) (τ : ℝ), 0 < τ ∧ ∀ i, m ≤ i → ∀ v, ‖v‖ = 1 → R i v τ → R i (rayleighUnit (rayleighStep (rayleighShift (T i) (sInf (rayleighBounds T R))) t v)) δ) (hs : ∀ i, N ≤ i → ∀ x y, ⟪T i x, y⟫_ℝ = ⟪x, T i y⟫_ℝ) : rayleighAttainable (fun i v δ => R i v δ ∧ ‖T i v - (sInf (rayleighBounds T R)) • v‖ ≤ δ) := by
  intro k η hη
  have he : 0 < t * η ^ 2 / 4 := by positivity
  obtain ⟨i, v, hk, hi, hv, hR, hlo, hup⟩ :=
    rayleigh_threshold_pick T R N M hT ha hr t ht hb hstab k η hη (t * η ^ 2 / 4) he
  refine ⟨i, v, hk, hv, hR, ?_⟩
  exact rayleigh_threshold_residual t η _ ht hη (norm_nonneg _)
    (rayleigh_threshold_difference T N M hT hs (sInf (rayleighBounds T R)) t ht hb i hi v hv
      (t * η ^ 2 / 4) he hlo hup)

end BMSZ.Theory.Paper.JAMS
