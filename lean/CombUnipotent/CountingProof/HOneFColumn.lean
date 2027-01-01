import CombUnipotent.CountingProof.HeckeCellCharacter

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Integral entries of a canonical column are real. -/
theorem star_complexColumn (i x : W) : star (complexColumn cs i x) = complexColumn cs i x := by
  simp [complexColumn]

end BMSZ.Counting.Hecke
