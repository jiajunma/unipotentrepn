import CombUnipotent.CountingProof.HOneAmbEntry
import CombUnipotent.CountingProof.HOneCosAllCell
import CombUnipotent.CountingProof.HeckeAmbientTypes

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {H G C V Z : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

/-- The extended diagonals agree on every copy. -/
theorem ambient_diagonal [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c : C) (i : H) (a : C) (h j : H) : componentDiagonal (ambientAction φ) (cosetBasis e d) (c,i) (1,h) (a,j) = rightDiagonal d i h j := by
  unfold rightDiagonal componentDiagonal
  by_cases hcell : (a, j) ∈ Wall.cell (ambientAction φ) (cosetBasis e d) (c, i)
  · have hcell' : j ∈ Wall.cell (doubleAction H) d i :=
      (ambient_product_cell_iff φ e he d c a i j).mp hcell
    rw [if_pos hcell, if_pos hcell']
    exact ambient_right_entry φ e he d a h j j
  · have hcell' : j ∉ Wall.cell (doubleAction H) d i := by
      intro hcell'
      exact hcell ((ambient_product_cell_iff φ e he d c a i j).mpr hcell')
    rw [if_neg hcell, if_neg hcell']

end BMSZ.Counting.Hecke
