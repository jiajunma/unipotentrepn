import CombUnipotent.CountingProof.HOneCosRepr
import CombUnipotent.CountingProof.HOneCosRight
import CombUnipotent.CountingProof.HOneCosSelf
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Every diagonal block of a right translation is the integral action. -/
theorem ambient_right_diagonal [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c : C) (h i j : H) : (cosetBasis e d).repr (ambientAction φ (1,h) (cosetBasis e d (c,i))) (c,j) = d.repr (doubleAction H (1,h) (d i)) j := by
  rw [cosetBasis_repr e d, cosetSlice_right φ e he, cosetBasis_same e d]

end BMSZ.Counting.Hecke
