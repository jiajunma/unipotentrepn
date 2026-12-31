import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitLeft
import CombUnipotent.AC.RowSplitRight

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- Simultaneous residue prescription. -/
theorem row_surjective (h : IsCoprime p q) : Function.Surjective (splitRow p q) := by
  intro x
  obtain ⟨w₁, hw₁⟩ := row_left h x.1
  obtain ⟨w₂, hw₂⟩ := row_right h x.2
  refine ⟨w₁ + w₂, ?_⟩
  rw [map_add, hw₁, hw₂]
  ext <;> simp

end BMSZ.AC.TypeA.Row
