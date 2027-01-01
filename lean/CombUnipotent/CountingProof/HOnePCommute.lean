import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePRightCommute

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Every left multiplier commutes with every simple right operator. -/
theorem product_commute_right (f : Regular W) (i : B) : Commute (product cs f) (actRight cs i) := by
  apply LinearMap.ext
  intro v
  change product cs f (actRight cs i v) = actRight cs i (product cs f v)
  induction f using Finsupp.induction_linear generalizing v with
  | zero =>
      simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply]
      rw [hx, hy]
  | single w c =>
      have hs : Finsupp.single w c = c • standard w := by
        simp [standard, OAI.KLInvariance.Hecke.basis, Finsupp.smul_single]
      rw [hs]
      have h := (standard_commute_right cs w i).eq
      have hv := congrArg (fun g : Module.End Scalars (Regular W) => g v) h
      change (product cs (standard w)) (actRight cs i v) =
        actRight cs i ((product cs (standard w)) v) at hv
      simp only [map_smul, LinearMap.smul_apply]
      rw [hv]

end BMSZ.Counting.Hecke
