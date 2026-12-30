import CombUnipotent.LeviExtension.RegularFiniteValues
import CombUnipotent.LeviExtension.RegularCoordinate
import CombUnipotent.LeviExtension.ValueBasis

/-! # Regular coefficients in a basis of values -/

namespace BMSZ.Theory.LeviExtension.Effective

/-- Expand a regular function in its own values, with regular coefficients
that all vanish wherever the function vanishes. -/
theorem value_expansion {G U : Type} [AddCommGroup U] [Module ℂ U]
    {A : Subalgebra ℂ (G → ℂ)} {x : G → U} (hx : x ∈ regular A U) :
    ∃ (n : ℕ) (a : Fin n → G) (b : Fin n → G → ℂ),
      (∀ i, b i ∈ A) ∧ (∀ g, x g = 0 → ∀ i, b i g = 0) ∧
      ∀ g, x g = ∑ i, b i g • x (a i) := by
  let _ := regular_finite_values hx
  obtain ⟨n, a, l, h⟩ := value_basis (𝕜 := ℂ) x
  refine ⟨n, a, fun i g ↦ l i (x g), fun i ↦ regular_coordinate hx (l i), ?_, h⟩
  intro g hg i
  change l i (x g) = 0
  rw [hg, map_zero]

end BMSZ.Theory.LeviExtension.Effective
