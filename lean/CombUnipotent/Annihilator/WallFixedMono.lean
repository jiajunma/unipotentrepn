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

/-- Increasing the stabilizer image can only decrease each weight. -/
theorem weight_antitone {H : Type} [Group H] [Finite H] (D₀ : Resolution G N) (φ : K →* G) (ψ : H →* G) (n : N) (h : Set.range φ ⊆ Set.range ψ) :
    weight D₀ ψ n ≤ weight D₀ φ n := by
  rw [wall_weight_fixed D₀ ψ n, wall_weight_fixed D₀ φ n]
  apply Submodule.finrank_mono
  intro v hv
  rw [mem_wall_fixed] at hv ⊢
  intro k
  obtain ⟨k', hk'⟩ := h (Set.mem_range_self k)
  rw [← hk']
  exact hv k'

end BMSZ.Counting.Continuation.AV
