import CombUnipotent.CountingProof.HOneCosAllCell
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- The mixed double cell has precisely all copies of the integral double cell. -/
theorem ambient_double_cell_iff [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c a : C) (i j : H) : (a,j) ∈ Wall.double (Wall.lhs (ambientAction φ)) (Wall.rhs (ambientAction φ)) (cosetBasis e d) (c,i) ↔ j ∈ Wall.double (Wall.lhs (doubleAction H)) (Wall.rhs (doubleAction H)) d i := by
  simpa only [Wall.double, Wall.cell, Wall.mixed, Set.mem_setOf_eq] using
    ambient_product_cell_iff φ e he d c a i j

end BMSZ.Counting.Hecke
