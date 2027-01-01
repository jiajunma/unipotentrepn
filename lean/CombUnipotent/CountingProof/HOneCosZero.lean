import CombUnipotent.CountingProof.HOneCosRepr
import CombUnipotent.CountingProof.HOneCosRight
import CombUnipotent.CountingProof.HOneCosOff
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Right translation has zero blocks between distinct cosets. -/
theorem ambient_right_off_diagonal [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c a : C) (h i j : H) (hne : c ≠ a) : (cosetBasis e d).repr (ambientAction φ (1,h) (cosetBasis e d (c,i))) (a,j) = 0 := by
  rw [cosetBasis_repr]
  rw [cosetSlice_right φ e he]
  rw [cosetBasis_other e d c a i hne]
  simp

end BMSZ.Counting.Hecke
