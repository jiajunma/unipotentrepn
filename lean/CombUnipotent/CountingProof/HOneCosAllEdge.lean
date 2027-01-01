import CombUnipotent.CountingProof.HOneCosAllForward
import CombUnipotent.CountingProof.HOneCosAllBackward
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Equivalence of ambient and integral product edges. -/
theorem ambient_product_edge_iff [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c a : C) (i j : H) :
    Wall.edge (ambientAction φ) (cosetBasis e d) (c,i) (a,j) ↔ Wall.edge (doubleAction H) d i j := by
  constructor
  · intro h
    exact ambient_product_edge_project φ e he d (c, i) (a, j) h
  · intro h
    exact ambient_product_edge_lift φ e he d c a i j h

end BMSZ.Counting.Hecke
