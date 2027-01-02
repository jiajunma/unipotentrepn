import CombUnipotent.Unitary.UFThresholdExtend
import CombUnipotent.Unitary.UFRayleighTime
import CombUnipotent.Unitary.UFThresholdModel
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The common operator bound supplies the needed positive perturbation size. -/
theorem rayleigh_threshold_stable (T : ℕ → V →ₗ[ℝ] V) (R : ℕ → V → ℝ → Prop) (N : ℕ) (M : ℝ) (hT : ∀ i, N ≤ i → ∀ v, ‖T i v‖ ≤ M * ‖v‖) (hM : 0 ≤ M) (ha : rayleighAttainable R) (hr : ∀ i v a b, a ≤ b → R i v a → R i v b) (hs : ∀ i, N ≤ i → ∀ x y, ⟪T i x, y⟫_ℝ = ⟪x, T i y⟫_ℝ) (hstable : ∀ t : ℝ, 0 < t → t * (M + |(sInf (rayleighBounds T R))|) ≤ 1 / 2 → ∀ δ : ℝ, 0 < δ → ∃ (m : ℕ) (τ : ℝ), 0 < τ ∧ ∀ i, m ≤ i → ∀ v, ‖v‖ = 1 → R i v τ → R i (rayleighUnit (rayleighStep (rayleighShift (T i) (sInf (rayleighBounds T R))) t v)) δ) : rayleighAttainable (fun i v δ => R i v δ ∧ ‖T i v - (sInf (rayleighBounds T R)) • v‖ ≤ δ) := by
  obtain ⟨t, ht, hb⟩ := rayleigh_time (M + |sInf (rayleighBounds T R)|) (add_nonneg hM (abs_nonneg _))
  exact rayleigh_threshold_extend T R N M hT ha hr t ht hb (hstable t ht hb) hs

end BMSZ.Theory.Paper.JAMS
