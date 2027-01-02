import CombUnipotent.Unitary.UFThresholdSelectTime
import CombUnipotent.Unitary.UFThresholdPositive
import CombUnipotent.Unitary.UFThresholdModel
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The first selection retains its given lower witness. -/
theorem rayleigh_threshold_first (T : ℕ → V →ₗ[ℝ] V) (R : ℕ → V → ℝ → Prop) (N : ℕ) (M : ℝ) (hT : ∀ i, N ≤ i → ∀ v, ‖T i v‖ ≤ M * ‖v‖) (hM : 0 ≤ M) (ha : rayleighAttainable R) (hr : ∀ i v a b, a ≤ b → R i v a → R i v b) (hs : ∀ i, N ≤ i → ∀ x y, ⟪T i x, y⟫_ℝ = ⟪x, T i y⟫_ℝ) (hstable : ∀ t : ℝ, 0 < t → t * (M + |(sInf (rayleighBounds T R))|) ≤ 1 / 2 → ∀ δ : ℝ, 0 < δ → ∃ (m : ℕ) (τ : ℝ), 0 < τ ∧ ∀ i, m ≤ i → ∀ v, ‖v‖ = 1 → R i v τ → R i (rayleighUnit (rayleighStep (rayleighShift (T i) (sInf (rayleighBounds T R))) t v)) δ) (c : ℝ) (h : ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∃ (i : ℕ) (v : V), k ≤ i ∧ ‖v‖ = 1 ∧ R i v δ ∧ c ≤ ⟪T i v, v⟫_ℝ) : ∃ β : ℝ, c ≤ β ∧ rayleighAttainable (fun i v δ => R i v δ ∧ ‖T i v - β • v‖ ≤ δ) := by
  refine ⟨sInf (rayleighBounds T R), ?_, ?_⟩
  · exact rayleigh_threshold_positive T R N M hT c h
  · exact rayleigh_threshold_stable T R N M hT hM ha hr hs hstable

end BMSZ.Theory.Paper.JAMS
