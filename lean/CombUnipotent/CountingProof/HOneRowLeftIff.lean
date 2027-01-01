import CombUnipotent.CountingProof.HOneRowLeftIndex
import CombUnipotent.CountingProof.HOneRowIff
import CombUnipotent.CountingProof.HeckeCosetRows

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- The left principal span is determined by all rows. -/
theorem ambient_left_principal_mem [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c : C) (i : H) (v : G → ℂ) : v ∈ Wall.basal (cosetBasis e d) {z : C × H | Wall.reach (Wall.lhs (ambientAction φ)) (cosetBasis e d) (c,i) z} ↔ ∀ a, cosetSlice e v a ∈ Wall.basal d {j : H | Wall.reach (Wall.lhs (doubleAction H)) d i j} := by
  rw [ambient_left_principal_indices φ e he d c i]
  exact coset_basal_iff e d _ v

end BMSZ.Counting.Hecke
