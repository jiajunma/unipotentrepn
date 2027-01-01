import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePColumnAdjoint

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- A left simple operator is self-adjoint. -/
theorem pairing_left (i : B) (f g : Regular W) :
    pairing W (actLeft cs i f) g = pairing W f (actLeft cs i g) := by
  induction f using Finsupp.induction_linear with
  | zero =>
      simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy]
  | single w c =>
      have hs : (Finsupp.single w c : Regular W) = c • standard w := by
        simp [standard, OAI.KLInvariance.Hecke.basis, Finsupp.smul_single]
      rw [hs]
      simp only [map_smul, LinearMap.smul_apply]
      rw [pairing_left_standard cs i w g]

end BMSZ.Counting.Hecke
