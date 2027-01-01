import CombUnipotent.CountingProof.HeckeDescents

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u u'
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')
variable {L L' : Type}

/-- There is no equality case in the simple length comparison. -/
theorem decreasing_iff_not_increasing (x : W) (i : B) : cs.length (x * cs.simple i) < cs.length x ↔ i ∉ increasingSet cs x := by
  change cs.length (x * cs.simple i) < cs.length x ↔ ¬ cs.length x < cs.length (x * cs.simple i)
  rcases cs.length_mul_simple x i with h | h <;> omega

end BMSZ.Counting.Hecke
