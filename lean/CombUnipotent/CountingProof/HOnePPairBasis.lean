import CombUnipotent.CountingProof.HeckeProduct

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The first basis argument reads a coefficient. -/
theorem pairing_standard (w : W) (f : Regular W) :
    pairing W (standard w) f = f w := by
  unfold pairing standard OAI.KLInvariance.Hecke.basis
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

end BMSZ.Counting.Hecke
