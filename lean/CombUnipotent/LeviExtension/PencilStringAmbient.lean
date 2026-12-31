import CombUnipotent.LeviExtension.PencilStringSpan
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # Coordinate-slot membership implies ambient membership -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (i : Fin n) (z : ℂ) (H : Submodule ℂ (Fin (n+1) → V))

/-- Coordinate-slot membership implies ambient membership. -/
theorem pencil_string_ambient (hs : ∀ x ∈ H, pencilChainDeformation i z x ∈ H) (ht : ∀ v : V, slot (Fin.last n) v ∈ H) : H = ⊤ := by
  have hslot : ∀ j : Fin (n+1), ∀ v : V, slot j v ∈ H :=
    pencil_string_span i z H hs ht
  refine le_antisymm le_top ?_
  intro x hx
  have hmem : (∑ j : Fin (n+1), slot j (x j)) ∈ H := by
    apply Submodule.sum_mem
    intro j hj
    exact hslot j (x j)
  have heq : (∑ j : Fin (n+1), slot j (x j)) = x := by
    funext k
    simp [slot]
  rw [heq] at hmem
  exact hmem

end BMSZ.Theory.LeviExtension.Effective
