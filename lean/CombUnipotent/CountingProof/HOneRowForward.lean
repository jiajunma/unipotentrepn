import CombUnipotent.CountingProof.HOneCosRepr
import CombUnipotent.CountingProof.HeckeCosetRows

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Every row of a vector in a lifted basal span lies in the given integral span. -/
theorem coset_basal_slice [Fintype C] [Fintype H] (e : C × H ≃ G) (d : Basis H ℂ (H → ℂ)) (I : Set H) (v : G → ℂ) (hv : v ∈ Wall.basal (cosetBasis e d) (Prod.snd ⁻¹' I)) (a : C) : cosetSlice e v a ∈ Wall.basal d I := by
  rw [Wall.in_basal] at hv ⊢
  intro j hj
  exact hv (a, j) (by
    rw [cosetBasis_repr e d v a j]
    exact hj)

end BMSZ.Counting.Hecke
