import CombUnipotent.TauCeti.GroupTheory.Coxeter.LongestElement
import CombUnipotent.KazhdanLusztig.Bruhat
import CombUnipotent.CountingProof.HOneExist
import CombUnipotent.CountingProof.HOneReverse
import CombUnipotent.CountingProof.HOneReverseRight

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Order and length reversal in a finite Coxeter system. -/
theorem finite_bruhat_reversal [Finite W] :
    ∃ b : W, cs.IsLongest b ∧ (∀ x, cs.length (b * x) + cs.length x = cs.length b) ∧
      ∀ x y, (OAI.KLInvariance.BruhatLE cs (b * y) (b * x) ↔ OAI.KLInvariance.BruhatLE cs x y) ∧
        (OAI.KLInvariance.BruhatLE cs (y * b) (x * b) ↔ OAI.KLInvariance.BruhatLE cs x y) := by
  obtain ⟨b, hb⟩ := exists_longest cs
  refine ⟨b, hb, fun x => hb.length_mul_left_add_length x, fun x y => ?_⟩
  exact ⟨bruhat_longest_left cs hb x y, bruhat_longest_right cs hb x y⟩

end BMSZ.Counting.Hecke
