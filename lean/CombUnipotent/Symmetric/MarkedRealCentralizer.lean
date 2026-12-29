import CombUnipotent.Symmetric.MarkedCartanCentralizer
import CombUnipotent.Symmetric.MarkedComplexify

/-! # Centralizers of the real Lie subalgebra and its complexification -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Complexification

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V G : Type*} [AddCommGroup V] [Module ℂ V] [Group G]
  {R : LieSubalgebra ℝ (End ℂ V)} (A : LieSubalgebra ℝ R) (ρ : G →* V ≃ₗ[ℂ] V)

/-- The group centralizing every member of the real Lie subalgebra. -/
def realCentralizer : Subgroup G := centralizer (complexify A) ρ

theorem mem_centralizer_iff (g : G) :
    g ∈ realCentralizer A ρ ↔ ∀ a ∈ A, Commute a.val (ρ g).toLinearMap := by
  rw [realCentralizer, mem_centralizer]
  constructor
  · intro h a ha
    exact h _ ⟨a, 0, ha, A.zero_mem, mix_real a⟩
  · rintro h _ ⟨u, v, hu, hv, rfl⟩
    exact (h u hu).add_left ((h v hv).smul_left Complex.I)

theorem realCentralizer_eq {n : ℕ} (B : Basis (Fin n) ℂ V)
    (h : complexify A = diagonalLie B) :
    realCentralizer A ρ = Frame.lineGroup B ρ := by
  rw [realCentralizer, h, centralizer_diagonal]

end BMSZ.Counting.Symmetric.Marked.Cartan
