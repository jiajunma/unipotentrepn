import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι τ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Scaling by a real number preserves skew symmetry. -/
theorem frequency_word_skew (D : ℕ → ι → V →ₗ[ℂ] V) (h : ℕ → ℝ) (hs : ∀ n i x y, ⟪x, D n i y⟫_ℂ = -⟪D n i x, y⟫_ℂ) : ∀ n i x y, ⟪x, (h n : ℂ) • (D n i (y))⟫_ℂ = -⟪(h n : ℂ) • (D n i (x)), y⟫_ℂ := by
  intro n i x y
  rw [inner_smul_right, inner_smul_left, hs n i x y]
  simp [mul_neg]

end BMSZ.Theory.Paper.JAMS
