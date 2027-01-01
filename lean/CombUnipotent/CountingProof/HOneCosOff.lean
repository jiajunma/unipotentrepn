import CombUnipotent.CountingProof.HOneCosRepr
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- The other slices of a basis vector vanish. -/
theorem cosetBasis_other [Fintype C] [Fintype H] (e : C × H ≃ G) (d : Basis H ℂ (H → ℂ)) (c a : C) (i : H) (h : c ≠ a) :
    cosetSlice e (cosetBasis e d (c,i)) a = 0 := by
  apply d.repr.injective
  ext j
  simp only [map_zero, Finsupp.zero_apply]
  rw [← cosetBasis_repr e d (cosetBasis e d (c, i)) a j]
  have hne : (c, i) ≠ (a, j) := by
    intro heq
    exact h (congrArg Prod.fst heq)
  have hne' : (a, j) ≠ (c, i) := Ne.symm hne
  rw [Basis.repr_self]
  simp [hne, hne']

end BMSZ.Counting.Hecke
