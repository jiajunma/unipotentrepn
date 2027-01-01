import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePPairRight
import CombUnipotent.CountingProof.HOnePPairBasis

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Symmetry of the bilinear form. -/
theorem pairing_comm (f g : Regular W) : pairing W f g = pairing W g f := by
  induction f using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single w c =>
      have hw : Finsupp.single w c = c • standard w := by
        simp [standard, OAI.KLInvariance.Hecke.basis, Finsupp.smul_single]
      rw [hw]
      simp only [map_smul, LinearMap.smul_apply, pairing_standard, pairing_standard_right]

end BMSZ.Counting.Hecke
