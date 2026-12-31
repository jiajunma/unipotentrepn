import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitReflect

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- A stable primary quotient preserves grades. -/
theorem row_natural (h : q ∣ p) (hp : aeval (-root p) p = 0) (hq : aeval (-root q) q = 0) :
    (algHomOfDvd R p q h).comp (reflectRow p p hp) =
      (reflectRow q q hq).comp (algHomOfDvd R p q h) := by
  apply AdjoinRoot.algHom_ext
  simp only [AlgHom.comp_apply, row_reflect, map_neg, algHomOfDvd_root]

end BMSZ.AC.TypeA.Row
