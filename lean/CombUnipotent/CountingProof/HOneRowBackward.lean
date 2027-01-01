import CombUnipotent.CountingProof.HOneCosRepr
import CombUnipotent.CountingProof.HeckeCosetRows

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Membership of every row suffices for membership in the lifted span. -/
theorem coset_basal_of_slices [Fintype C] [Fintype H] (e : C × H ≃ G) (d : Basis H ℂ (H → ℂ)) (I : Set H) (v : G → ℂ) (h : ∀ a, cosetSlice e v a ∈ Wall.basal d I) : v ∈ Wall.basal (cosetBasis e d) (Prod.snd ⁻¹' I) := by
  rw [Wall.in_basal]
  rintro ⟨a, j⟩ hp
  change j ∈ I
  exact (Wall.in_basal d I (cosetSlice e v a)).mp (h a) j
    (by simpa only [cosetBasis_repr] using hp)

end BMSZ.Counting.Hecke
