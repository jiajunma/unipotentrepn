import CombUnipotent.CountingProof.HOneCosRealize
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Lift a product edge between arbitrary copies. -/
theorem ambient_product_edge_lift [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c a : C) (i j : H) (h : Wall.edge (doubleAction H) d i j) : Wall.edge (ambientAction φ) (cosetBasis e d) (c,i) (a,j) := by
  unfold Wall.edge at h ⊢
  rcases h with ⟨⟨p, h0⟩, hne⟩
  obtain ⟨g, hg⟩ := ambient_block_realize φ e he d c a p
  refine ⟨(g, h0), ?_⟩
  rw [hg h0 i j]
  exact hne

end BMSZ.Counting.Hecke
