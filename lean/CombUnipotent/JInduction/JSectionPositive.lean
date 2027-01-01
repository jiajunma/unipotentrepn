import CombUnipotent.JInduction.Passage

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H C U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- A nonzero subgroup map has a positive dimensional source. -/
theorem nonzero_restriction_domain [FiniteDimensional ℂ U] (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) : 0 < finrank ℂ U := by
  rw [finrank_pos_iff]
  rcases subsingleton_or_nontrivial U with hU | hU
  · letI := hU
    exfalso
    apply hf
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    have hx : x = 0 := Subsingleton.elim x 0
    change f.toLinearMap x = (0 : U →ₗ[ℂ] V) x
    rw [hx]
    simp only [map_zero, LinearMap.zero_apply]
  · exact hU

end BMSZ.Counting.JInduction
