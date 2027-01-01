import CombUnipotent.JInduction.JGenerateTop
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Equivariant maps out of the generated space vanish if they vanish on the lift. -/
theorem generated_map_zero (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (a : A.IntertwiningMap ((generated φ A P f).toRepresentation.comp φ)) (ha : ∀ x, (a x).val = f x) (Z0 : Representation ℂ G Z) (L : (generated φ A P f).toRepresentation.IntertwiningMap Z0) (h : ∀ x, L (a x) = 0) : L = 0 := by
  have htop : L.ker = ⊤ := by
    apply generated_lift_spans φ A P f a ha L.ker
    intro x
    rw [IntertwiningMap.mem_ker]
    exact h x
  apply IntertwiningMap.ext (LinearMap.ext fun x => ?_)
  change L x = 0
  have hx : x ∈ L.ker := by
    rw [htop]
    exact Submodule.mem_top
  rw [IntertwiningMap.mem_ker] at hx
  exact hx

end BMSZ.Counting.JInduction
