import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The right subgroup action before quotienting. -/
theorem column_section_right_factor (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (φ : H →* G) (A : Representation ℂ H U) (q : V →ₗ[ℂ] U) (he : ∀ h : H, ∀ y : V, q (P (φ h) y) = A h (q y)) (T : U →ₗ[ℂ] Z) (h : H) : (T.comp (q.comp i.toLinearMap)).comp (S (φ h)) = (T.comp (A h)).comp (q.comp i.toLinearMap) := by
  apply LinearMap.ext
  intro w
  change T (q (i (S (φ h) w))) = T (A h (q (i w)))
  rw [Representation.IntertwiningMap.isIntertwining S P i (φ h) w, he h (i w)]

end BMSZ.Counting.JInduction
