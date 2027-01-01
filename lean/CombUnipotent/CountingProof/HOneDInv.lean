import CombUnipotent.CountingProof.HeckeInversion

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Inversion of indices preserves the sign. -/
theorem lengthSign_inv (z : W) : lengthSign cs z⁻¹ = lengthSign cs z := by
  unfold lengthSign
  rw [cs.length_inv]

end BMSZ.Counting.Hecke
