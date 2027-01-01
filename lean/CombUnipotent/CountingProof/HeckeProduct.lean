import CombUnipotent.CountingProof.HeckeAction

/-! # Bilinear multiplication and the standard pairing in H1 -/

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Extend the normalized left operators linearly in the basis index. -/
def product : Regular W →ₗ[Scalars] Module.End Scalars (Regular W) :=
  Finsupp.linearCombination Scalars (fun w : W =>
    (OAI.KLInvariance.Hecke.standardUnit cs parameter w).val)

/-- The bilinear form whose first basis vectors read the corresponding coefficients. -/
def pairing (W : Type v) : Regular W →ₗ[Scalars] Regular W →ₗ[Scalars] Scalars :=
  Finsupp.linearCombination Scalars (fun w : W =>
    (Finsupp.lapply w : Regular W →ₗ[Scalars] Scalars))

/-- Coefficient of the identity index in the normalized basis. -/
def trace (W : Type v) [Group W] : Regular W →ₗ[Scalars] Scalars :=
  Finsupp.lapply 1

end BMSZ.Counting.Hecke
