import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOneRBasis

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Inversion of indices is involutive. -/
theorem invertIndex_square (f : Regular W) : invertIndex W (invertIndex W f) = f := by
  induction f using Finsupp.induction_linear with
  | zero =>
      simp only [map_zero]
  | add x y hx hy =>
      simp only [map_add, hx, hy]
  | single w c =>
      simp only [show Finsupp.single w c = c • standard w by
        simp [standard, OAI.KLInvariance.Hecke.basis, Finsupp.smul_single],
        map_smul, invertIndex_standard, inv_inv]

end BMSZ.Counting.Hecke
