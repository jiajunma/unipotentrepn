import CombUnipotent.CountingProof.HOneCosSystem
import CombUnipotent.JInduction.Passage
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Trace
import CombUnipotent.JInduction.JProjectDetermine
import CombUnipotent.JInduction.JProjectInvariant
import CombUnipotent.JInduction.JProjectFixed
import CombUnipotent.JInduction.JProjectSum

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z V : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup V] [Module ℂ V]

/-- The conjugates of the subgroup projection sum to the specified scalar on the simple ambient constituent. -/
theorem coset_projection_sum [Fintype G] [Fintype H] [Fintype C] [FiniteDimensional ℂ Z] [FiniteDimensional ℂ U] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (S : Representation ℂ G Z) (hS : S.IsIrreducible) (A : Representation ℂ H U) (a : A.IntertwiningMap (S.comp φ)) (q : Representation.IntertwiningMap (S.comp φ) A) (hqa : q.toLinearMap.comp a.toLinearMap = LinearMap.id) : (∑ c : C, linHom S S (e (c,1)) (a.toLinearMap.comp q.toLinearMap)) = ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ) / (finrank ℂ Z : ℂ)) • (LinearMap.id : Module.End ℂ Z) := by
  apply coset_scalar_of_trace S hS
  · intro k
    exact coset_action_sum_fixed φ e he (linHom S S)
      (a.toLinearMap.comp q.toLinearMap)
      (fun h => subgroup_projection_fixed φ S A a q h) k
  · exact coset_projection_trace e S a.toLinearMap q.toLinearMap hqa

end BMSZ.Counting.JInduction
