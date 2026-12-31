import CombUnipotent.LeviExtension.PencilChainTarget
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # Substitution and power addition give the required equality -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (i : Fin n) (z : ℂ) (v : V)

/-- Substitution and power addition give the required equality. -/
theorem pencil_chain_limit (i : Fin n) (z : ℂ) (v : V) (hj : i.rev.val ≤ i.val + 1) : (pencilChainDeformation i z ^ i.val) (slot i.succ v) = (pencilChainDeformation i z ^ (n - 1)) (slot (Fin.last n) v) := by
  have hi : i.val < n := i.isLt
  have h := pencil_chain_target (V := V) (n := n) (i := i) (z := z) (v := v) (hj := hj)
  rw [← h]
  rw [← Module.End.mul_apply, ← pow_add]
  rw [show i.val + (n - 1 - i.val) = n - 1 by omega]

end BMSZ.Theory.LeviExtension.Effective
