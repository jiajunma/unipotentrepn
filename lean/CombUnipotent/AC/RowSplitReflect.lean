import CombUnipotent.AC.RowPath

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- Substitution takes the generator to the negative generator. -/
theorem row_reflect (h : aeval (-root q) p = 0) :
    reflectRow p q h (root p) = -root q := by
  unfold reflectRow
  exact AdjoinRoot.liftAlgHom_root ..

end BMSZ.AC.TypeA.Row
