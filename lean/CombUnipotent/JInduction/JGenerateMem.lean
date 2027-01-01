import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Every value belongs to the generated subrepresentation. -/
theorem generated_mem (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V)
    (f : A.IntertwiningMap (P.comp φ)) (x : U) :
    f x ∈ generated φ A P f := by
  change P.asModuleEquiv.symm (f x) ∈
    Submodule.span (MonoidAlgebra ℂ G)
      (Set.range fun y => P.asModuleEquiv.symm (f y))
  exact Submodule.subset_span ⟨x, rfl⟩

end BMSZ.Counting.JInduction
