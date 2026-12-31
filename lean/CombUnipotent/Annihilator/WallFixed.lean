import CombUnipotent.Annihilator.WallCells

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent Representation JInduction
open scoped Classical
open Finset
variable {G K N V : Type} [Group G] [Finite G] [Group K] [Finite K] [Fintype N]
  [AddCommGroup V] [Module ℂ V]

/-- The stabilizer factor is the dimension of the actual fixed vectors. -/
theorem wall_weight_fixed (D₀ : Resolution G N) (φ : K →* G) (n : N) : weight D₀ φ n = finrank ℂ (characterSpace 1 ((D₀.action n).comp φ)) := by
  rw [weight, inducedMultiplicity_eq]

end BMSZ.Counting.Continuation.AV
