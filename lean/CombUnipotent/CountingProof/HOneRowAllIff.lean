import CombUnipotent.CountingProof.HOneRowAllIndex
import CombUnipotent.CountingProof.HOneRowIff
import CombUnipotent.CountingProof.HeckeCosetRows

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- The product principal span is determined by all rows. -/
theorem ambient_principal_mem [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c : C) (i : H) (v : G → ℂ) : v ∈ Wall.basal (cosetBasis e d) {z : C × H | Wall.reach (ambientAction φ) (cosetBasis e d) (c,i) z} ↔ ∀ a, cosetSlice e v a ∈ Wall.basal d {j : H | Wall.reach (doubleAction H) d i j} := by
  rw [ambient_principal_indices φ e he d c i]
  exact coset_basal_iff e d _ v

end BMSZ.Counting.Hecke
