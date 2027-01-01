import CombUnipotent.CountingProof.HeckeProduct

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- A left multiplier is determined by its value at the identity. -/
theorem multiplier_ext {A B₁ : Module.End Scalars (Regular W)}
    (hA : ∀ i : B, Commute A (actRight cs i))
    (hB : ∀ i : B, Commute B₁ (actRight cs i))
    (h : A (standard 1) = B₁ (standard 1)) :
    A = B₁ := by
  exact OAI.KLInvariance.Hecke.commuting_ext cs parameter hA hB h

end BMSZ.Counting.Hecke
