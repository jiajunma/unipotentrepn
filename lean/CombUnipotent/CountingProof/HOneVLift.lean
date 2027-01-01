import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVBuild
import CombUnipotent.CountingProof.HOneVBound

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Lift a simple ascent from the available shorter columns. -/
theorem column_lift (i : B) (x : W) (hx : cs.length x < cs.length (cs.simple i * x))
    (ih : ∀ z, cs.length z < cs.length (cs.simple i * x) → ∃ g, IsColumn cs z g) :
    ∃ f, IsColumn cs (cs.simple i * x) f := by
  classical
  have h : ∀ z : W, ∃ g : Regular W,
      cs.length z < cs.length (cs.simple i * x) → IsColumn cs z g := by
    intro z
    by_cases hz : cs.length z < cs.length (cs.simple i * x)
    · obtain ⟨g, hg⟩ := ih z hz
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun hlt => (hz hlt).elim⟩
  choose F hF using h
  refine ⟨shifted cs i (F x) - correction cs i x (F x) F, ?_⟩
  refine column_ascent cs i (hF x hx) hx F ?_
  intro z hz
  exact hF z (lt_of_le_of_lt (descentSet_le cs i hz) hx)

end BMSZ.Counting.Hecke
