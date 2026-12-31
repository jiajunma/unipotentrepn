import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitSplit

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The residual unit has a unique simultaneous lift. -/
theorem grade_lift (h : IsCoprime p q) :
    ∃! e, splitRow p q e = (1, 0) := by
  obtain ⟨e, he⟩ := (row_split h).2 (1, 0)
  refine ⟨e, he, ?_⟩
  intro y hy
  exact (row_split h).1 (hy.trans he.symm)

end BMSZ.AC.TypeA.Row
