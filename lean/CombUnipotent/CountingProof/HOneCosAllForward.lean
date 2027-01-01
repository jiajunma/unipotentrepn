import CombUnipotent.CountingProof.HOneCosProject
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Project a product edge to the integral indices. -/
theorem ambient_product_edge_project [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (u v : C × H) (h : Wall.edge (ambientAction φ) (cosetBasis e d) u v) : Wall.edge (doubleAction H) d u.2 v.2 := by
  rcases u with ⟨c, i⟩
  rcases v with ⟨a, j⟩
  rcases h with ⟨⟨g, k⟩, hw⟩
  obtain ⟨p, hp⟩ := ambient_block_project φ e he d g k c a i j hw
  exact ⟨(p, k), hp⟩

end BMSZ.Counting.Hecke
