import CombUnipotent.CountingProof.HeckeCellCharacter

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The sign of the identity. -/
theorem complexSign_one : complexSign cs (1 : W) = 1 := by
  unfold complexSign
  rw [cs.length_one, pow_zero]

end BMSZ.Counting.Hecke
