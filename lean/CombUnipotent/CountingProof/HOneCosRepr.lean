import CombUnipotent.CountingProof.HOneCosCoordinate
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Read the ambient coordinate in the integral basis. -/
theorem cosetBasis_repr [Fintype C] [Fintype H] (e : C × H ≃ G) (d : Basis H ℂ (H → ℂ)) (v : G → ℂ) (c : C) (j : H) : (cosetBasis e d).repr v (c,j) = d.repr (cosetSlice e v c) j := by
  rw [cosetBasis, Basis.ofEquivFun_repr_apply]
  exact cosetCoordinates_apply e d v c j

end BMSZ.Counting.Hecke
