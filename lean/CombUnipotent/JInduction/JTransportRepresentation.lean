import CombUnipotent.JInduction.JTransportUnit
import CombUnipotent.JInduction.JTransportMul
import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- Bundle the action of both groups on the family. -/
theorem blockTransport_representation (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (A : Representation ℂ H U) : ∃ R : Representation ℂ (G × H) (C → Module.End ℂ U), ∀ x, R x = blockTransport e A x := by
  refine ⟨{ toFun := blockTransport e A
            map_one' := blockTransport_one e A
            map_mul' := fun x y => blockTransport_mul φ e he A x y }, ?_⟩
  intro x
  rfl

end BMSZ.Counting.JInduction
