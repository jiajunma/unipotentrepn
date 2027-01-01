import CombUnipotent.JInduction.JGenerateNoMap
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Any earlier degree missing the source misses the generated representation. -/
theorem generated_no_occurrence [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ Z] (φ : H →* G) (A : Representation ℂ H U)
    (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ))
    (Z0 : Representation ℂ G Z)
    (h : finrank ℂ (A.IntertwiningMap (Z0.comp φ)) = 0) :
    finrank ℂ ((generated φ A P f).toRepresentation.IntertwiningMap Z0) = 0 := by
  by_contra hfin
  have hpos : 0 < finrank ℂ ((generated φ A P f).toRepresentation.IntertwiningMap Z0) :=
    Nat.pos_of_ne_zero hfin
  haveI : Nontrivial ((generated φ A P f).toRepresentation.IntertwiningMap Z0) :=
    finrank_pos_iff.mp hpos
  obtain ⟨L, hL⟩ := exists_ne (0 : (generated φ A P f).toRepresentation.IntertwiningMap Z0)
  exact hL (generated_no_map φ A P f Z0 h L)

end BMSZ.Counting.JInduction
