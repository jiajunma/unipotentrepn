import CombUnipotent.CountingProof.HOneRowLeftIndex
import CombUnipotent.CountingProof.HOneRowMap
import CombUnipotent.CountingProof.HeckeCosetRows

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- The left principal span is the full sum of the corresponding integral spans. -/
theorem ambient_left_principal_span [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c : C) (i : H) : Submodule.map (cosetRows e).toLinearMap (Wall.basal (cosetBasis e d) {z : C × H | Wall.reach (Wall.lhs (ambientAction φ)) (cosetBasis e d) (c,i) z}) = Submodule.pi Set.univ (fun _ : C => Wall.basal d {j : H | Wall.reach (Wall.lhs (doubleAction H)) d i j}) := by
  rw [ambient_left_principal_indices φ e he d c i]
  exact cosetRows_basal e d {j : H | Wall.reach (Wall.lhs (doubleAction H)) d i j}

end BMSZ.Counting.Hecke
