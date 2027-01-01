import CombUnipotent.TauCeti.GroupTheory.Coxeter.LongestElement
import CombUnipotent.KazhdanLusztig.Bruhat

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Existence of a longest element for every finite Coxeter group. -/
theorem exists_longest [Finite W] : ∃ b : W, cs.IsLongest b := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image (Finset.univ : Finset W) cs.length
    ⟨1, Finset.mem_univ 1⟩
  refine ⟨b, cs.isLongest_iff_forall_length_le.mpr ?_⟩
  intro v
  exact hb v (Finset.mem_univ v)

end BMSZ.Counting.Hecke
