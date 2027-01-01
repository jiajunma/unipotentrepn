import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Every subrepresentation containing the values contains the ambient span. -/
theorem generated_le (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (S : Subrepresentation P) (hS : ∀ x, f x ∈ S) : generated φ A P f ≤ S := by
  intro v hv
  have hspan :
      Submodule.span (MonoidAlgebra ℂ G)
          (Set.range fun x => P.asModuleEquiv.symm (f x)) ≤
        Subrepresentation.asSubmodule S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    change f x ∈ S
    exact hS x
  change v ∈ Submodule.span (MonoidAlgebra ℂ G)
    (Set.range fun x => P.asModuleEquiv.symm (f x)) at hv
  change v ∈ Subrepresentation.asSubmodule S
  exact hspan hv

end BMSZ.Counting.JInduction
