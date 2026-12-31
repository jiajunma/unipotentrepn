import CombUnipotent.Annihilator.WallCells
import CombUnipotent.Annihilator.WallFixed
import CombUnipotent.Annihilator.WallFixedVector

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent Representation JInduction
open scoped Classical
open Finset
variable {G K N V : Type} [Group G] [Finite G] [Group K] [Finite K] [Fintype N]
  [AddCommGroup V] [Module ℂ V]

/-- A trivial stabilizer contributes the entire dimension of the type. -/
theorem weight_trivial_image (D₀ : Resolution G N) (φ : K →* G) (n : N) (hφ : ∀ k, φ k = 1) :
    weight D₀ φ n = finrank ℂ (D₀.rep n).V := by
  rw [wall_weight_fixed]
  have htop : characterSpace 1 ((D₀.action n).comp φ) = ⊤ := by
    ext v
    rw [mem_wall_fixed]
    simp [hφ]
  have hfin := congrArg
    (fun W : Submodule ℂ (D₀.rep n).V => finrank ℂ ↥W) htop
  exact hfin.trans (by simp)

end BMSZ.Counting.Continuation.AV
