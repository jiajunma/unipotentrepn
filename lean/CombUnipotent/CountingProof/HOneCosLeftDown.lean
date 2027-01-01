import CombUnipotent.CountingProof.HOneCosLeftForward
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Project all left paths. -/
theorem ambient_left_path_project [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (u v : C × H) (h : Wall.reach (Wall.lhs (ambientAction φ)) (cosetBasis e d) u v) : Wall.reach (Wall.lhs (doubleAction H)) d u.2 v.2 := by
  change Relation.ReflTransGen
    (Wall.edge (Wall.lhs (ambientAction φ)) (cosetBasis e d)) u v at h
  change Relation.ReflTransGen
    (Wall.edge (Wall.lhs (doubleAction H)) d) u.2 v.2
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h_last ih =>
      exact Relation.ReflTransGen.tail ih
        (ambient_left_edge_project φ e he d _ _ h_last)

end BMSZ.Counting.Hecke
