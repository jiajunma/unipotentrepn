import CombUnipotent.JInduction.JBlockRight
import CombUnipotent.JInduction.JBlockSplit
import CombUnipotent.JInduction.JTransportEvaluate
import CombUnipotent.JInduction.JTransportRestrict
import CombUnipotent.JInduction.JBlockModel
import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H C U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Simultaneous identities for the equivariant splitting. -/
theorem equivariant_block_section [Fintype G] [Fintype H] [Fintype C] [FiniteDimensional ℂ U] [FiniteDimensional ℂ Z] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (S : Representation ℂ G Z) (hS : S.IsIrreducible) (A : Representation ℂ H U) (a : A.IntertwiningMap (S.comp φ)) (q : Representation.IntertwiningMap (S.comp φ) A) (ha : q.toLinearMap.comp a.toLinearMap = LinearMap.id) (hu : 0 < finrank ℂ U) : (∀ T : U →ₗ[ℂ] Z, blockEvaluate S (fun c => e (c,1)) a.toLinearMap (blockRestrict S (fun c => e (c,1)) q.toLinearMap ((finrank ℂ Z : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) T) = T) ∧ IsCompl (LinearMap.range (blockRestrict S (fun c => e (c,1)) q.toLinearMap ((finrank ℂ Z : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))))) (LinearMap.ker (blockEvaluate S (fun c => e (c,1)) a.toLinearMap)) ∧ finrank ℂ (LinearMap.ker (blockEvaluate S (fun c => e (c,1)) a.toLinearMap)) = Fintype.card C * finrank ℂ U ^ 2 - finrank ℂ U * finrank ℂ Z ∧ (∀ (x : G × H) (B : C → Module.End ℂ U), blockEvaluate S (fun c => e (c,1)) a.toLinearMap (blockTransport e A x B) = biOperators S A x (blockEvaluate S (fun c => e (c,1)) a.toLinearMap B)) ∧ (∀ (x : G × H) (T : U →ₗ[ℂ] Z), blockRestrict S (fun c => e (c,1)) q.toLinearMap ((finrank ℂ Z : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) (biOperators S A x T) = blockTransport e A x (blockRestrict S (fun c => e (c,1)) q.toLinearMap ((finrank ℂ Z : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) T)) := by
  obtain ⟨_, _, hcompl, hdim⟩ := block_split φ e he S hS A a q ha hu
  refine ⟨?_, hcompl, hdim, ?_, ?_⟩
  · intro T
    exact block_right_inverse φ e he S hS A a q ha hu T
  · intro x B
    exact blockTransport_evaluate φ e he S A a x B
  · intro x T
    exact blockTransport_restrict φ e he S A q ((finrank ℂ Z : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) x T

end BMSZ.Counting.JInduction
