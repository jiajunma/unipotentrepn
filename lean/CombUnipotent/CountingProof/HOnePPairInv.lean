import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePPairBasis
import CombUnipotent.CountingProof.HOnePInvCoeff
import CombUnipotent.CountingProof.HOneRBasis

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Index inversion is self-adjoint. -/
theorem pairing_invertIndex (f g : Regular W) :
    pairing W (invertIndex W f) g = pairing W f (invertIndex W g) := by
  induction f using Finsupp.induction_linear with
  | zero =>
      simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy]
  | single w c =>
      have hsingle : (Finsupp.single w c : Regular W) = c • standard w := by
        simp [standard, OAI.KLInvariance.Hecke.basis, Finsupp.smul_single]
      rw [hsingle]
      simp only [map_smul, LinearMap.smul_apply, invertIndex_standard,
        pairing_standard, invertIndex_coeff]

end BMSZ.Counting.Hecke
