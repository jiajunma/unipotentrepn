import CombUnipotent.CountingProof.HeckeCellCharacter

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Integral entries of a signed column are real. -/
theorem star_complexDual (b i x : W) : star (complexDual cs b i x) = complexDual cs b i x := by
  simp [complexDual]

end BMSZ.Counting.Hecke
