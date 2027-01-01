import CombUnipotent.CountingProof.HOneAmbOccurrence
import CombUnipotent.CountingProof.HeckeAmbientTypes

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {H G C V Z : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

/-- The occurrence set is the full preimage under projection. -/
theorem ambient_occurrence_set [FiniteDimensional ℂ V] [Fintype C] [Fintype H]
    (φ : H →* G) (e : C × H ≃ G)
    (he : ∀ c x, e (c,x) = e (c,1) * φ x)
    (d : Basis H ℂ (H → ℂ)) (X : Representation ℂ H V) :
    {z : C × H | ambientMultiplicity φ e d z X ≠ 0} = Prod.snd ⁻¹' {i : H | cellMultiplicity d i X ≠ 0} := by
  apply Set.ext
  rintro ⟨c, i⟩
  exact ambient_occurs_iff φ e he d c i X

end BMSZ.Counting.Hecke
