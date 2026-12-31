import CombUnipotent.LeviExtension.PencilChainSum
import CombUnipotent.LeviExtension.PencilChainSwap
import CombUnipotent.LeviExtension.PencilChainDeformation
import CombUnipotent.LeviExtension.PencilChainLift

/-! # Trace the pencil chain by applying the sum identity at the reversed index -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (i : Fin n) (z : ℂ) (v : V)

/-- Trace the pencil chain by applying the sum identity at the reversed index. -/
theorem pencil_chain_trace (hi : i.val ≤ i.rev.val + 1) :
    (∑ m ∈ Finset.range (n + 1), (pencilChainDeformation i z ^ (n - m)) (pencilChainLift i.rev ((shift n ^ m) (slot (Fin.last n) v)))) =
      (pencilChainDeformation i z ^ (n - 1)) (slot (Fin.last n) v) := by
  have H := pencil_chain_sum i.rev z v (by simpa using hi)
  rw [pencil_chain_swap i z] at H
  exact H

end BMSZ.Theory.LeviExtension.Effective
