import CombUnipotent.JInduction.JTransportSum
import CombUnipotent.JInduction.JTransportLeftTerm
import CombUnipotent.JInduction.JBlockEvaluate
import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- Evaluation intertwines the two actions. -/
theorem blockTransport_evaluate [Fintype C] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (S : Representation ℂ G Z) (A : Representation ℂ H U) (a : A.IntertwiningMap (S.comp φ)) (x : G × H) (B : C → Module.End ℂ U) : blockEvaluate S (fun i => e (i,1)) a.toLinearMap (blockTransport e A x B) = biOperators S A x (blockEvaluate S (fun i => e (i,1)) a.toLinearMap B) := by
  apply LinearMap.ext
  intro v
  rw [biOperators_apply]
  simp only [blockEvaluate_apply]
  rw [map_sum]
  rw [← block_dest_sum φ e he x.1
    (fun t => S (e (t, 1)) (a.toLinearMap (blockTransport e A x B t v)))]
  apply Finset.sum_congr rfl
  intro c hc
  simpa using blockTransport_left_term φ e he S A a x B c v

end BMSZ.Counting.JInduction
