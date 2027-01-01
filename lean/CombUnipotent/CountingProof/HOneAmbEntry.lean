import CombUnipotent.CountingProof.HOneCosDiagonal
import CombUnipotent.CountingProof.HeckeAmbientTypes

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {H G C V Z : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

/-- Read any integral right entry in the ambient action. -/
theorem ambient_right_entry [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c : C) (h i j : H) : basedEntry (ambientAction φ) (cosetBasis e d) (1,h) (c,i) (c,j) = basedEntry (doubleAction H) d (1,h) i j := by
  simpa only [basedEntry] using ambient_right_diagonal φ e he d c h i j

end BMSZ.Counting.Hecke
