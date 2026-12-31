import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # Diagonalizing a single-entry slot gives the signed scalar in the same slot -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (Q : ClassicalSpace V) (i : Fin n) (z : ℂ)

/-- Diagonalizing a single-entry slot gives the signed scalar in the same slot. -/
theorem pencil_chain_diagonal (Q : ClassicalSpace V) :
    ∀ (j : Fin (n + 1)) (u : V), diag Q n (slot j u) = slot j (((-1 : ℂ) ^ j.val) • Q.S u) := by
  intro j u
  funext k
  rw [diag_eval]
  by_cases h : k = j
  · subst k
    simp [slot]
  · simp [slot, h, Ne.symm h]

end BMSZ.Theory.LeviExtension.Effective
