import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVBase
import CombUnipotent.CountingProof.HOneVLift

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Existence of a bar-fixed column for every element. -/
theorem canonical_exists (y : W) : ∃ f, IsColumn cs y f := by
  have h : ∀ n : ℕ, ∀ z : W, cs.length z = n → ∃ f, IsColumn cs z f := by
    intro n
    refine Nat.strong_induction_on n (fun n ih => ?_)
    intro z hlen
    by_cases hz : z = 1
    · subst z
      exact ⟨standard (1 : W), isColumn_one cs⟩
    · obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hz
      have hx : cs.length (cs.simple i * z) <
          cs.length (cs.simple i * (cs.simple i * z)) := by
        rw [cs.simple_mul_simple_cancel_left]
        exact hi
      have hih : ∀ w, cs.length w <
          cs.length (cs.simple i * (cs.simple i * z)) →
          ∃ g, IsColumn cs w g := by
        intro w hw
        rw [cs.simple_mul_simple_cancel_left] at hw
        exact ih (cs.length w) (by rw [← hlen]; exact hw) w rfl
      have hres := column_lift cs i (cs.simple i * z) hx hih
      simpa only [cs.simple_mul_simple_cancel_left] using hres
  exact h (cs.length y) y rfl

end BMSZ.Counting.Hecke
