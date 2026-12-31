import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitReflect

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- Two substitutions recover the original algebra map. -/
theorem row_square (h : aeval (-root q) p = 0) (k : aeval (-root p) q = 0) :
    (reflectRow q p k).comp (reflectRow p q h) = AlgHom.id R (AdjoinRoot p) := by
  apply AdjoinRoot.algHom_ext
  change reflectRow q p k (reflectRow p q h (root p)) = root p
  rw [row_reflect h, map_neg, row_reflect k, neg_neg]

end BMSZ.AC.TypeA.Row
