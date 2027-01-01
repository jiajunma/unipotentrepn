import CombUnipotent.CountingProof.HOneCosAllStay
import CombUnipotent.CountingProof.HOneCosAllBackward
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Lift product paths to specified endpoints, even for a path of length zero. -/
theorem ambient_product_path_lift [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c a : C) (i j : H) (h : Wall.reach (doubleAction H) d i j) : Wall.reach (ambientAction φ) (cosetBasis e d) (c,i) (a,j) := by
  induction h generalizing a with
  | refl =>
      exact Relation.ReflTransGen.single
        (ambient_product_edge_lift φ e he d c a i i
          (integral_product_identity d i))
  | tail hprev hstep ih =>
      exact Relation.ReflTransGen.tail (ih c)
        (ambient_product_edge_lift φ e he d c a _ _ hstep)

end BMSZ.Counting.Hecke
