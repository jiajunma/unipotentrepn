import CombUnipotent.CountingProof.HeckeColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Strict powers of zero. -/
theorem strictPowers_zero : StrictPowers 0 := by
  intro n hn
  rfl

end BMSZ.Counting.Hecke
