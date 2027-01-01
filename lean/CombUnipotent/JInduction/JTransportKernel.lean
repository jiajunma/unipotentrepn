import CombUnipotent.JInduction.JTransportEvaluate
import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- The kernel of evaluation is stable. -/
theorem blockTransport_kernel [Fintype C] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (S : Representation ℂ G Z) (A : Representation ℂ H U) (a : A.IntertwiningMap (S.comp φ)) (x : G × H) (B : C → Module.End ℂ U) (hb : B ∈ LinearMap.ker (blockEvaluate S (fun i => e (i,1)) a.toLinearMap)) : blockTransport e A x B ∈ LinearMap.ker (blockEvaluate S (fun i => e (i,1)) a.toLinearMap) := by
  rw [LinearMap.mem_ker] at hb ⊢
  rw [blockTransport_evaluate φ e he S A a x B, hb]
  exact map_zero _

end BMSZ.Counting.JInduction
