import CombUnipotent.CountingProof.HOneCosLeftDown
import CombUnipotent.CountingProof.HOneCosLeftUp
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Projection and lift identify left reachability in every copy. -/
theorem ambient_left_path_iff [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c a : C) (i j : H) : Wall.reach (Wall.lhs (ambientAction φ)) (cosetBasis e d) (c,i) (a,j) ↔ Wall.reach (Wall.lhs (doubleAction H)) d i j := by
  constructor
  · intro h
    exact ambient_left_path_project φ e he d (c, i) (a, j) h
  · intro h
    exact ambient_left_path_lift φ e he d c a i j h

end BMSZ.Counting.Hecke
