import CombUnipotent.Unitary.UFWordDilate
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι τ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The complementary power recovers the same total scaling even at zero. -/
theorem frequency_word_degree (B : ι → V →ₗ[ℂ] V) (x : V) (z : ℂ) (r : ℕ) (a : List ι) (hj : a.length ≤ r) :
    z ^ (r - a.length) * ⟪x, frequencyWord (fun i => z • B i) a x⟫_ℂ = z ^ r * ⟪x, frequencyWord B a x⟫_ℂ := by
  rw [frequency_word_dilate B x z a, inner_smul_right]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]

end BMSZ.Theory.Paper.JAMS
