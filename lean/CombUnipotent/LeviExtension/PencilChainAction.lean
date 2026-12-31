import CombUnipotent.LeviExtension.PencilChainLift
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # The pencil chain lift acts by insertion of the specified coordinate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (Q : ClassicalSpace V) (i : Fin n) (z : ℂ)

/-- The pencil chain lift acts by insertion of the specified coordinate. -/
theorem pencil_chain_action {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (i : Fin n) : ∀ x : Fin (n + 1) → V, pencilChainLift i x = slot i.succ (x i.castSucc) := by
  intro x
  simp [pencilChainLift]

end BMSZ.Theory.LeviExtension.Effective
