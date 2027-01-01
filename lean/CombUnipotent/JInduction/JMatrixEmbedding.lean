import CombUnipotent.CountingProof.WeylFibre
import CombUnipotent.JInduction.JGenerateMem

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The restricted linear map into the generated space is injective for a simple source. -/
theorem generated_matrix_injective (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) (hA : A.IsIrreducible) :
    Function.Injective (f.toLinearMap.codRestrict (generated φ A P f).toSubmodule (generated_mem φ A P f)) := by
  letI := hA
  have hf' : Function.Injective f := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  intro x y hxy
  apply hf'
  exact congrArg Subtype.val hxy

end BMSZ.Counting.JInduction
