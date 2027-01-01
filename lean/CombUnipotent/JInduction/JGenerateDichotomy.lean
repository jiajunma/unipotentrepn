import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- A subrepresentation with scalar projection is zero or the whole space. -/
theorem subrep_scalar_projection (P : Representation ℂ G V) (S : Subrepresentation P) (c : ℂ) (h : ∀ x : V, c • x ∈ S) (e : ∀ x ∈ S, c • x = x) : S = ⊥ ∨ S = ⊤ := by
  by_cases hc : c = 0
  · left
    apply le_antisymm
    · intro x hx
      change x ∈ (⊥ : Submodule ℂ V)
      rw [Submodule.mem_bot]
      have hx0 := e x hx
      rw [hc, zero_smul] at hx0
      exact hx0.symm
    · exact bot_le
  · right
    apply eq_top_iff.mpr
    intro x hx
    have hxS := h (c⁻¹ • x)
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul] at hxS
    exact hxS

end BMSZ.Counting.JInduction
