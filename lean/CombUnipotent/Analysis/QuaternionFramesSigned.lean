import CombUnipotent.Analysis.QuaternionFramesWeights
import CombUnipotent.Analysis.HeisenbergPartial

/-! # Arbitrary real Cartan parameters before moving to a chamber -/

noncomputable section
namespace BMSZ.Analysis.QuaternionFrames
open Heisenberg

variable {l : ℕ}

/-- A finite choice of partial quarter turns resolves all signs,
including the two axes outside their closed chambers. -/
theorem signed_turn (w : Coord l) :
    ∃ s : Fin l → Bool,
      (Partial.rot (fun i ↦ s i = true)).UnitaryFrame ∧
      ∀ h, (Partial.rot (fun i ↦ s i = true)).sym (diagonal w h) =
        diagonal (fun i ↦ |w i|) ((Partial.rot (fun i ↦ s i = true)).sym h) := by
  refine ⟨fun i ↦ decide (w i < 0),Partial.unitary _,fun h ↦ ?_⟩
  refine Point.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) rfl
  all_goals
    by_cases he : w i < 0
    · simp only [Partial.rot_q,Partial.rot_p,decide_eq_true he,↓reduceIte,diagonal,
        MulEquiv.coe_mk,Equiv.coe_fn_mk,dilate,Pi.neg_apply,abs_of_neg he,neg_neg,mul_neg]
    · simp only [Partial.rot_q,Partial.rot_p,decide_eq_false he,Bool.false_eq_true,↓reduceIte,
        diagonal,MulEquiv.coe_mk,Equiv.coe_fn_mk,dilate,Pi.neg_apply,abs_of_nonneg (le_of_not_gt he)]

theorem all_signs (t r : ℝ) :
    ∃ R : Implementer 8, R.UnitaryFrame ∧
      ∀ h, R.sym (diagonal (weights t r) h) =
        diagonal (fun i ↦ |weights t r i|) (R.sym h) := by
  obtain ⟨s,h₁,h₂⟩ := signed_turn (weights t r)
  exact ⟨_,h₁,h₂⟩

end BMSZ.Analysis.QuaternionFrames
