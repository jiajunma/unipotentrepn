import CombUnipotent.CountingProof.HOneCosRealize
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Lift a left edge between arbitrary copies. -/
theorem ambient_left_edge_lift [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c a : C) (i j : H) (h : Wall.edge (Wall.lhs (doubleAction H)) d i j) :
    Wall.edge (Wall.lhs (ambientAction φ)) (cosetBasis e d) (c,i) (a,j) := by
  rcases h with ⟨p, hp⟩
  obtain ⟨g, hg⟩ := ambient_block_realize φ e he d c a p
  refine ⟨g, ?_⟩
  change (cosetBasis e d).repr (ambientAction φ (g, 1) (cosetBasis e d (c, i))) (a, j) ≠ 0
  rw [hg 1 i j]
  change d.repr (doubleAction H (p, 1) (d i)) j ≠ 0 at hp
  exact hp

end BMSZ.Counting.Hecke
