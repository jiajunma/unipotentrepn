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

/-- Longest translation interchanges increase and decrease. -/
theorem longest_increasing_iff {b : W} (hb : cs.IsLongest b) (x : W) (i : B) :
    i ∈ increasingSet cs (b * x) ↔ cs.length (x * cs.simple i) < cs.length x := by
  change cs.length (b * x) < cs.length ((b * x) * cs.simple i) ↔
    cs.length (x * cs.simple i) < cs.length x
  rw [mul_assoc b x (cs.simple i)]
  have h₁ := hb.length_mul_left_add_length x
  have h₂ := hb.length_mul_left_add_length (x * cs.simple i)
  omega

end BMSZ.Counting.Hecke
