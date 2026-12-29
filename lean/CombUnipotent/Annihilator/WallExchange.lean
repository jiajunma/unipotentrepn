import CombUnipotent.Annihilator.WallGenerators

/-! # Deletion in a simple word and chamber freeness
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.WallSystem
open scoped Classical

variable {X I : Type*} (S : WallSystem X I)

theorem word_append (l m : List I) :
    S.word (l ++ m) = S.word l * S.word m := by
  simp [word]

/-- Locate the letter whose deletion absorbs the extra reflection.
The reflection need not itself be simple. -/
theorem exchange {l : List I} (hl : ∀ b ∈ l, S.Simple b) {a : I}
    (ha : S.val a (S.word l S.base) < 0) :
    ∃ (p : List I) (b : I) (q : List I), l = p ++ b :: q ∧
      S.act a * S.word p = S.word p * S.act b := by
  induction l generalizing a with
  | nil =>
    norm_num [word, S.unit] at ha
  | cons d l ih =>
    have hd := hl d (List.mem_cons_self ..)
    have ht (b : I) (hb : b ∈ l) := hl b (List.mem_cons_of_mem _ hb)
    by_cases h : a = d
    · subst a
      exact ⟨[], d, l, rfl, by simp [word]⟩
    rw [S.word_cons, Equiv.Perm.mul_apply, S.transport] at ha
    have hn : S.val (S.pull d a) (S.word l S.base) < 0 := by
      by_contra hh
      exact (not_lt.mpr (mul_nonneg (hd a h).le (le_of_not_gt hh))) ha
    obtain ⟨p, b, q, rfl, e⟩ := ih ht hn
    refine ⟨d :: p, b, q, rfl, ?_⟩
    rw [S.word_cons, ← mul_assoc, S.conjugate, mul_assoc, e, mul_assoc]

theorem delete_crossing {l : List I} (hl : ∀ b ∈ l, S.Simple b) {a : I}
    (ha : S.val a (S.word l S.base) < 0) :
    ∃ m : List I, m.length < l.length ∧ (∀ b ∈ m, S.Simple b) ∧
      S.word m = S.act a * S.word l := by
  obtain ⟨p, b, q, rfl, h⟩ := S.exchange hl ha
  refine ⟨p ++ q, ?_, ?_, ?_⟩
  · simp
  · intro i hi
    apply hl
    simpa only [List.mem_append, List.mem_cons] using
      (show i ∈ p ∨ i = b ∨ i ∈ q from
        (List.mem_append.mp hi).imp_right Or.inr)
  · rw [S.word_append, S.word_append, S.word_cons, ← mul_assoc, h,
      mul_assoc, ← mul_assoc (S.act b), S.act_sq, one_mul]

/-- The identity is the only chamber-preserving element of the
generated group. This includes systems with no walls. -/
theorem chamber_free {g : Equiv.Perm X} (hg : g ∈ S.group)
    (h : ∀ a, 0 ≤ S.val a (g S.base)) : g = 1 := by
  suffices aux : ∀ n : ℕ, ∀ l : List I, l.length = n → (∀ a ∈ l, S.Simple a) →
      (∀ a, 0 ≤ S.val a (S.word l S.base)) → S.word l = 1 by
    obtain ⟨l, hl, rfl⟩ := S.simple_word hg
    exact aux _ l rfl hl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hn hl hh
    cases l with
    | nil => simp [word]
    | cons a l =>
      have hn' := hh a
      rw [S.word_cons, Equiv.Perm.mul_apply, S.neg] at hn'
      have ha := lt_of_le_of_ne (neg_nonneg.mp hn') (S.regular_word l a)
      obtain ⟨m, hm, hs, he⟩ := S.delete_crossing
        (fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)) ha
      subst n
      rw [S.word_cons, ← he]
      rw [S.word_cons, ← he] at hh
      exact ih _ (hm.trans (Nat.lt_succ_self _)) m rfl hs hh

end BMSZ.Counting.Continuation.AV.WallSystem
