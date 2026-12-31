import CombUnipotent.Annihilator.WallCells

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent Representation JInduction
open scoped Classical
open Finset
variable {G K N V : Type} [Group G] [Finite G] [Group K] [Finite K] [Fintype N]
  [AddCommGroup V] [Module ℂ V]

/-- The character-space test uses all elements of the wall. -/
theorem mem_wall_fixed (ρ : Representation ℂ G V) (φ : K →* G) (v : V) :
    v ∈ characterSpace 1 (ρ.comp φ) ↔ ∀ k, ρ (φ k) v = v := by
  change (∀ k, ρ (φ k) v = ((1 : K →* ℂ) k) • v) ↔ ∀ k, ρ (φ k) v = v
  simp

end BMSZ.Counting.Continuation.AV
