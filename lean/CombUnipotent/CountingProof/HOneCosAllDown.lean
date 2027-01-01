import CombUnipotent.CountingProof.HOneCosAllForward
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Project all product paths. -/
theorem ambient_product_path_project [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (u v : C × H) (h : Wall.reach (ambientAction φ) (cosetBasis e d) u v) : Wall.reach (doubleAction H) d u.2 v.2 := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail h hstep ih =>
      exact Relation.ReflTransGen.tail ih
        (ambient_product_edge_project φ e he d _ _ hstep)

end BMSZ.Counting.Hecke
