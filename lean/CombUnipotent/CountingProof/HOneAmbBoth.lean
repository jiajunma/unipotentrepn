import CombUnipotent.CountingProof.HOneCosAllPath
import CombUnipotent.CountingProof.HeckeAmbientTypes

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {H G C V Z : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

/-- Two-sided paths are equivalent on the two occurrence models. -/
theorem ambient_both_iff [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c a : C) (i j : H) : Wall.both (Wall.lhs (ambientAction φ)) (Wall.rhs (ambientAction φ)) (cosetBasis e d) (c,i) (a,j) ↔ Wall.both (Wall.lhs (doubleAction H)) (Wall.rhs (doubleAction H)) d i j := by
  rw [Wall.mixed, Wall.mixed]
  exact ambient_product_path_iff φ e he d c a i j

end BMSZ.Counting.Hecke
