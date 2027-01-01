import CombUnipotent.CountingProof.HOneCosRepr
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- The slice on the supporting coset is the integral vector. -/
theorem cosetBasis_same [Fintype C] [Fintype H] (e : C × H ≃ G) (d : Basis H ℂ (H → ℂ)) (c : C) (i : H) : cosetSlice e (cosetBasis e d (c,i)) c = d i := by
  classical
  apply d.repr.injective
  apply Finsupp.ext
  intro j
  rw [← cosetBasis_repr e d (cosetBasis e d (c, i)) c j]
  by_cases h : i = j
  · subst j
    simp
  · have hne : (c, i) ≠ (c, j) := by
      intro heq
      exact h (congrArg Prod.snd heq)
    simp [h, hne]

end BMSZ.Counting.Hecke
