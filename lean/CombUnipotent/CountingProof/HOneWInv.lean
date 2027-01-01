import CombUnipotent.CountingProof.HeckeCells

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Inverse signs. -/
theorem complexSign_inv (x : W) : complexSign cs x⁻¹ = complexSign cs x := by
  simp only [complexSign, cs.length_inv]

end BMSZ.Counting.Hecke
