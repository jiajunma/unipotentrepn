import CombUnipotent.CountingProof.HeckeCellCharacter

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Conjugation leaves the right factor alone. -/
theorem changeLeft_right {b : W} (hb : cs.IsLongest b) (g : W) : changeLeft b (1, g) = (1, g) := by
  simp [changeLeft, hb.mul_self]

end BMSZ.Counting.Hecke
