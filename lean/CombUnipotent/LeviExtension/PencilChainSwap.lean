import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # Reversing twice and commuting addition give the same deformation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (i : Fin n) (z : ℂ) (v : V)

/-- Reversing twice and commuting addition give the same deformation. -/
theorem pencil_chain_swap (i : Fin n) (z : ℂ) : pencilChainDeformation (V := V) i.rev z = pencilChainDeformation i z := by
  unfold pencilChainDeformation pencilChainMatrix
  rw [Fin.rev_rev]
  rw [add_comm (pencilChainLift (V := V) i.rev) (pencilChainLift (V := V) i)]

end BMSZ.Theory.LeviExtension.Effective
