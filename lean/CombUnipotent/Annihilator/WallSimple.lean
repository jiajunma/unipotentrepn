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

/-- An extreme wall among the most negative tests is simple. -/
theorem simple_negative {x : X} (hx : ∃ a, S.val a x < 0) :
    ∃ a, S.Simple a ∧ S.val a x < 0 := by
  have hn : (S.crossed x).Nonempty := by
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, (S.mem_crossed x a).mpr ha⟩
  obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image (S.crossed x) (fun i ↦ S.val i x) hn
  have hd0 := (S.mem_crossed x d).mp hd
  have lower (i : I) : S.val d x ≤ S.val i x := by
    by_cases hi : S.val i x < 0
    · exact hmin i ((S.mem_crossed x i).mpr hi)
    · exact hd0.le.trans (le_of_not_gt hi)
  let u := (S.crossed x).filter fun i ↦ S.val i x = S.val d x
  obtain ⟨a, ha, hext⟩ := S.extreme_test u ⟨d, Finset.mem_filter.mpr ⟨hd, rfl⟩⟩
  obtain ⟨_, had⟩ := Finset.mem_filter.mp ha
  have mem (i : I) (h : S.val i x = S.val d x) : i ∈ u :=
    Finset.mem_filter.mpr ⟨(S.mem_crossed x i).mpr (h.trans_lt hd0), h⟩
  refine ⟨a, ?_, had.trans_lt hd0⟩
  intro b hne
  apply lt_of_not_ge
  intro h
  obtain ⟨t, ht, e⟩ := S.crossing_relation (lt_of_le_of_ne h (S.regular a b))
  have he := e x
  rw [had] at he
  have hb : S.val b x = S.val d x := by
    linarith only [he, lower b, mul_le_mul_of_nonneg_left (lower (S.pull a b)) ht.le]
  have hc : S.val (S.pull a b) x = S.val d x := by
    apply mul_left_cancel₀ ht.ne'
    linarith only [he, hb]
  exact hne (hext b (mem b hb) (S.pull a b) (mem _ hc) t ht e)

end BMSZ.Counting.Continuation.AV.WallSystem
