import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitInjective
import CombUnipotent.AC.RowSplitSurjective

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- Coprime factors split over an arbitrary coefficient ring. -/
theorem row_split (h : IsCoprime p q) :
    Function.Bijective (splitRow p q) := by
  exact ⟨row_injective h, row_surjective h⟩

end BMSZ.AC.TypeA.Row
