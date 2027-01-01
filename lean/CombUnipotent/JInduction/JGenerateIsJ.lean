import CombUnipotent.JInduction.JGenerateSimple
import CombUnipotent.JInduction.JGenerateFirst
import CombUnipotent.JInduction.JGenerateSource
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The polynomial occurrence generates the actual truncated induction. -/
theorem generated_isJ [Finite G] [FiniteDimensional ℂ U] {I : Type} [Fintype I] (φ : H →* G) (ψ : G →* SignedPerm I) (A : Representation ℂ H U) (d : ℕ) (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (ha : A.IsIrreducible) (h : First (occurrence (ψ.comp φ) A) d) (f : A.IntertwiningMap (((poly I d).comp ψ).comp φ)) (hf : f ≠ 0) : IsJ φ ψ A (generated φ A ((poly I d).comp ψ) f).toRepresentation d := by
  have hm : finrank ℂ (A.IntertwiningMap (((poly I d).comp ψ).comp φ)) = 1 :=
    h.at_degree
  refine ⟨hφ, hψ, ha, ?_, h, ?_, ?_⟩
  · exact generated_irreducible φ A ((poly I d).comp ψ) f hf hm
  · exact generated_first φ A (fun n => (poly I n).comp ψ) d h f hf
  · exact generated_source_once φ A ((poly I d).comp ψ) f hf hm

end BMSZ.Counting.JInduction
