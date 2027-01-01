import CombUnipotent.JInduction.JTransportChangeTerm
import CombUnipotent.JInduction.JBlockEvaluate
import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- The evaluation is independent of the coset coordinates. -/
theorem block_switch_evaluate [Fintype C] (φ : H →* G) (S : Representation ℂ G Z) (A : Representation ℂ H U) (a : A.IntertwiningMap (S.comp φ)) (d : C → G) (w : C → H) (B : C → Module.End ℂ U) : blockEvaluate S (fun c => d c * φ (w c)) a.toLinearMap (fun c => (A (w c)⁻¹).comp (B c)) = blockEvaluate S d a.toLinearMap B := by
  apply LinearMap.ext
  intro v
  rw [blockEvaluate_apply, blockEvaluate_apply]
  apply Finset.sum_congr rfl
  intro c hc
  exact block_switch_term φ S A a d w B c v

end BMSZ.Counting.JInduction
