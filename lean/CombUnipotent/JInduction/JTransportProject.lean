import CombUnipotent.JInduction.JTransportEvaluate
import CombUnipotent.JInduction.JTransportRestrict
import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- The composite on the family commutes with both actions. -/
theorem blockTransport_projection [Fintype C] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (S : Representation ℂ G Z) (A : Representation ℂ H U) (a : A.IntertwiningMap (S.comp φ)) (q : Representation.IntertwiningMap (S.comp φ) A) (z : ℂ) (x : G × H) (B : C → Module.End ℂ U) :
  blockRestrict S (fun i => e (i,1)) q.toLinearMap z (blockEvaluate S (fun i => e (i,1)) a.toLinearMap (blockTransport e A x B)) = blockTransport e A x (blockRestrict S (fun i => e (i,1)) q.toLinearMap z (blockEvaluate S (fun i => e (i,1)) a.toLinearMap B)) := by
  rw [blockTransport_evaluate φ e he S A a x B]
  exact blockTransport_restrict φ e he S A q z x _

end BMSZ.Counting.JInduction
