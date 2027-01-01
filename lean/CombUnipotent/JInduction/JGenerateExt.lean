import CombUnipotent.JInduction.JGenerateKernel
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Values on the subgroup image determine every ambient map. -/
theorem generated_map_ext (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (a : A.IntertwiningMap ((generated φ A P f).toRepresentation.comp φ)) (ha : ∀ x, (a x).val = f x) (Z0 : Representation ℂ G Z) (L M : (generated φ A P f).toRepresentation.IntertwiningMap Z0) (h : ∀ x, L (a x) = M (a x)) : L = M := by
  apply sub_eq_zero.mp
  apply generated_map_zero φ A P f a ha Z0 (L - M)
  intro x
  change L (a x) - M (a x) = 0
  exact sub_eq_zero.mpr (h x)

end BMSZ.Counting.JInduction
