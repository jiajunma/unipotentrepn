import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Inversion preserves the strong order. -/
theorem bruhat_inverse (cs : CoxeterSystem M W) {x y : W} (h : BruhatLE cs x y) : BruhatLE cs x⁻¹ y⁻¹ := by
  change Relation.ReflTransGen (BruhatStep cs) x y at h
  change Relation.ReflTransGen (BruhatStep cs) x⁻¹ y⁻¹
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hxy hyz ih =>
      exact Relation.ReflTransGen.tail ih (bruhatStep_inv cs hyz)

end BMSZ.Counting.Hecke
