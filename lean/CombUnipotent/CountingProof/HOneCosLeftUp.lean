import CombUnipotent.CountingProof.HOneCosLeftStay
import CombUnipotent.CountingProof.HOneCosLeftBackward
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Lift left paths to specified endpoints, even for a path of length zero. -/
theorem ambient_left_path_lift [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c a : C) (i j : H) (h : Wall.reach (Wall.lhs (doubleAction H)) d i j) : Wall.reach (Wall.lhs (ambientAction φ)) (cosetBasis e d) (c,i) (a,j) := by
  induction h generalizing a with
  | refl =>
      exact Relation.ReflTransGen.single
        (ambient_left_edge_lift φ e he d c a i i (integral_left_identity d i))
  | tail _hpath hedge ih =>
      exact Relation.ReflTransGen.tail (ih c)
        (ambient_left_edge_lift φ e he d c a _ _ hedge)

end BMSZ.Counting.Hecke
