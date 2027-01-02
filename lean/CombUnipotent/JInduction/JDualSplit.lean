import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Dual.Lemmas
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.JDualInject

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G X Y : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

/-- There is an equivariant retraction over the full finite subgroup. -/
theorem right_dual_split [Finite G] (H : Subgroup G) (hH : H = ⊤) (U : Representation ℂ G X) (hU : U.IsIrreducible) (A : Representation ℂ H Y) (i : Representation.IntertwiningMap (U.comp H.subtype) A) (hi : i ≠ 0) : ∃ q : A.IntertwiningMap (U.comp H.subtype), ∀ x, q (i x) = x := by
  haveI : Finite H := Finite.of_injective (fun x : H => (x : G))
    (fun a b h => Subtype.ext h)
  exact retract i (right_dual_inject H hH U hU A i hi)

end BMSZ.Counting.JInduction
