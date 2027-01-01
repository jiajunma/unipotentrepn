import CombUnipotent.TauCeti.GroupTheory.Coxeter.LongestElement
import CombUnipotent.KazhdanLusztig.Bruhat

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Agreement of the two strong Bruhat step predicates. -/
theorem bruhat_step_iff (x y : W) : OAI.KLInvariance.BruhatStep cs x y ↔ cs.BruhatStep x y := by
  constructor
  · rintro ⟨hxy, t, ht, hyt⟩
    exact ⟨t, ht, hyt, hxy⟩
  · rintro ⟨t, ht, hyt, hxy⟩
    exact ⟨hxy, t, ht, hyt⟩

end BMSZ.Counting.Hecke
