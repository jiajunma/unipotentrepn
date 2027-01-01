import CombUnipotent.CountingProof.HOneCosProject
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Project a left edge to the integral indices. -/
theorem ambient_left_edge_project [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (u v : C × H) (h : Wall.edge (Wall.lhs (ambientAction φ)) (cosetBasis e d) u v) :
    Wall.edge (Wall.lhs (doubleAction H)) d u.2 v.2 := by
  rcases u with ⟨c, i⟩
  rcases v with ⟨a, j⟩
  rcases h with ⟨g, hg⟩
  exact ambient_block_project φ e he d g 1 c a i j hg

end BMSZ.Counting.Hecke
