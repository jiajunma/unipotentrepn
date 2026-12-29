import CombUnipotent.Annihilator.WallExtreme

/-! # Simple wall descent by minimizing a real test
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.WallSystem
open scoped Classical

variable {X I : Type*} (S : WallSystem X I)

theorem act_sq (a : I) :
  S.act a * S.act a = 1 := by
  apply Equiv.ext
  intro x
  exact S.twice a x

theorem regular_word (l : List I) (a : I) :
  S.val a (S.word l S.base) ≠ 0 := by
  induction l generalizing a with
  | nil =>
      rw [show S.word [] S.base = S.base by simp [WallSystem.word]]
      rw [S.unit a]
      exact one_ne_zero
  | cons b l ih =>
      have hword : S.word (b :: l) S.base =
          S.act b (S.word l S.base) := by
        simp [WallSystem.word, Equiv.Perm.mul_apply]
      rw [hword, S.transport b a]
      exact mul_ne_zero (S.regular b a) (ih (S.pull b a))

theorem crossing_relation {a b : I} (h : S.val b (S.act a S.base) < 0) :
  ∃ t : ℝ, 0 < t ∧ ∀ x, S.val b x + t * S.val (S.pull a b) x = (1+t) * S.val a x := by
  refine ⟨-S.val b (S.act a S.base), neg_pos.mpr h, fun x => ?_⟩
  have hchange := S.change a b x
  rw [S.transport a b x] at hchange
  simpa only [neg_mul, sub_eq_add_neg] using hchange

end BMSZ.Counting.Continuation.AV.WallSystem
