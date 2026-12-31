import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # The midpoint index satisfies the reverse-value inequalities -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (i : Fin n) (z : ℂ) (v : V)

/-- The midpoint index satisfies the reverse-value inequalities. -/
theorem pencil_chain_center (hn : 0 < n) : ∃ i : Fin n, i.val ≤ i.rev.val + 1 ∧ i.rev.val ≤ i.val + 1 := by
  refine ⟨⟨n / 2, by omega⟩, ?_, ?_⟩
  · rw [Fin.val_rev]
    simp only [Fin.val_mk]
    omega
  · rw [Fin.val_rev]
    simp only [Fin.val_mk]
    omega

end BMSZ.Theory.LeviExtension.Effective
