import CombUnipotent.CountingProof.HOneAmbProject
import CombUnipotent.CountingProof.HOneAmbLift
import CombUnipotent.CountingProof.HeckeAmbientTypes

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {H G C V Z : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

/-- The relation on right types is unchanged in the ambient model. -/
theorem ambient_order_iff [FiniteDimensional ℂ V] [FiniteDimensional ℂ Z] [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (X : Representation ℂ H V) (Y : Representation ℂ H Z) : ambientOrder φ e d X Y ↔ ConstituentOrder d X Y := by
  constructor
  · exact ambient_order_project φ e he d X Y
  · exact ambient_order_lift φ e he d X Y

end BMSZ.Counting.Hecke
