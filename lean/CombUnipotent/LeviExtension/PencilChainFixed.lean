import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # Both sides are the same power of the deformation applied to x -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (i : Fin n) (z : ℂ)

/-- Both sides are the same power of the deformation applied to x. -/
theorem pencil_chain_fixed (m : ℕ) (x : Fin (n+1) → V) : (pencilChainDeformation i z ^ m) (pencilChainDeformation i z x) = pencilChainDeformation i z ((pencilChainDeformation i z ^ m) x) := by
  let X : End ℂ (Fin (n+1) → V) := pencilChainDeformation i z
  change ((X ^ m) * X) x = (X * X ^ m) x
  rw [← pow_succ, ← pow_succ']

end BMSZ.Theory.LeviExtension.Effective
