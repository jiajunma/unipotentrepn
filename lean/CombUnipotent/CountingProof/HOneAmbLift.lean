import CombUnipotent.CountingProof.HOneAmbCopies
import CombUnipotent.CountingProof.HOneAmbOccurrence
import CombUnipotent.CountingProof.HOneAmbBoth
import CombUnipotent.CountingProof.HeckeAmbientTypes

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {H G C V Z : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

/-- A single copy suffices to lift any pair of witnesses. -/
theorem ambient_order_lift [FiniteDimensional ℂ V] [FiniteDimensional ℂ Z] [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (X : Representation ℂ H V) (Y : Representation ℂ H Z) (h : ConstituentOrder d X Y) : ambientOrder φ e d X Y := by
  classical
  obtain ⟨c⟩ := ambient_copy_nonempty e
  rcases h with ⟨i, j, hX, hY, hboth⟩
  refine ⟨(c, i), (c, j), ?_, ?_, ?_⟩
  · exact (ambient_occurs_iff φ e he d c i X).2 hX
  · exact (ambient_occurs_iff φ e he d c j Y).2 hY
  · exact (ambient_both_iff φ e he d c c i j).2 hboth

end BMSZ.Counting.Hecke
