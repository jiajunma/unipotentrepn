import CombUnipotent.JInduction.Definition

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The actual ambient group span of the image of a map into a restriction. -/
def generated (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V)
    (f : A.IntertwiningMap (P.comp φ)) : Subrepresentation P :=
  Subrepresentation.ofSubmodule' (ρ := P)
    (Submodule.span (MonoidAlgebra ℂ G) (Set.range fun x => P.asModuleEquiv.symm (f x)))

end BMSZ.Counting.JInduction
