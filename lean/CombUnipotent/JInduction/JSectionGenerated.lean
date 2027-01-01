import CombUnipotent.JInduction.JGenerateSimple
import CombUnipotent.JInduction.JSectionPositive
import CombUnipotent.JInduction.JSectionPair
import CombUnipotent.JInduction.JSectionEquations
import CombUnipotent.JInduction.JBlockModel
import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H C U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The equivariant block splitting on the actual generated constituent. -/
theorem generated_block_section [Fintype G] [Fintype H] [Fintype C] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) (hA : A.IsIrreducible) (hm : finrank ℂ (A.IntertwiningMap (P.comp φ)) = 1) : ∃ a : A.IntertwiningMap ((generated φ A P f).toRepresentation.comp φ), ∃ q : Representation.IntertwiningMap ((generated φ A P f).toRepresentation.comp φ) A, (∀ x, (a x).val = f x) ∧ q.toLinearMap.comp a.toLinearMap = LinearMap.id ∧ (∀ T : U →ₗ[ℂ] (generated φ A P f).toSubmodule, blockEvaluate (generated φ A P f).toRepresentation (fun c => e (c,1)) a.toLinearMap (blockRestrict (generated φ A P f).toRepresentation (fun c => e (c,1)) q.toLinearMap ((finrank ℂ (generated φ A P f).toSubmodule : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) T) = T) ∧ IsCompl (LinearMap.range (blockRestrict (generated φ A P f).toRepresentation (fun c => e (c,1)) q.toLinearMap ((finrank ℂ (generated φ A P f).toSubmodule : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))))) (LinearMap.ker (blockEvaluate (generated φ A P f).toRepresentation (fun c => e (c,1)) a.toLinearMap)) ∧ finrank ℂ (LinearMap.ker (blockEvaluate (generated φ A P f).toRepresentation (fun c => e (c,1)) a.toLinearMap)) = Fintype.card C * finrank ℂ U ^ 2 - finrank ℂ U * finrank ℂ (generated φ A P f).toSubmodule ∧ (∀ (x : G × H) (B : C → Module.End ℂ U), blockEvaluate (generated φ A P f).toRepresentation (fun c => e (c,1)) a.toLinearMap (blockTransport e A x B) = biOperators (generated φ A P f).toRepresentation A x (blockEvaluate (generated φ A P f).toRepresentation (fun c => e (c,1)) a.toLinearMap B)) ∧ (∀ (x : G × H) (T : U →ₗ[ℂ] (generated φ A P f).toSubmodule), blockRestrict (generated φ A P f).toRepresentation (fun c => e (c,1)) q.toLinearMap ((finrank ℂ (generated φ A P f).toSubmodule : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) (biOperators (generated φ A P f).toRepresentation A x T) = blockTransport e A x (blockRestrict (generated φ A P f).toRepresentation (fun c => e (c,1)) q.toLinearMap ((finrank ℂ (generated φ A P f).toSubmodule : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) T)) := by
  obtain ⟨a, q, ha, hqa⟩ := generated_split_pair φ A P f hf hA
  refine ⟨a, q, ha, hqa, ?_⟩
  exact equivariant_block_section φ e he (generated φ A P f).toRepresentation
    (generated_irreducible φ A P f hf hm) A a q hqa
    (nonzero_restriction_domain φ A P f hf)

end BMSZ.Counting.JInduction
