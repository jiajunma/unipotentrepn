import CombUnipotent.Annihilator.PositiveBracket

/-! # A nonempty sum of positive roots cannot vanish -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem positive_sum_ne_zero (l : List B.Weight) (hp : ∀ a ∈ l, a ∈ R.positive)
    (hn : l ≠ []) : l.sum ≠ 0 := by
  suffices aux : ∀ n : ℕ, ∀ t : List B.Weight, t.length = n →
      (∀ a ∈ t, a ∈ R.positive) → t ≠ [] → t.sum ≠ 0 from
    aux l.length l rfl hp hn
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ht hpos hne hzero
    cases t with
    | nil => exact hne rfl
    | cons a t =>
      have ha : a ∈ R.positive := hpos a (by simp)
      -- The head contributes two, so some tail term has negative real pairing.
      have hex : ∃ b ∈ t, (b (R.coroot a)).re < 0 := by
        by_contra! hnonneg
        have hsum : ∀ u : List B.Weight, (∀ b ∈ u, 0 ≤ (b (R.coroot a)).re) →
            0 ≤ (u.sum (R.coroot a)).re := by
          intro u
          induction u with
          | nil => simp
          | cons b u ihu =>
            intro hu
            rw [List.sum_cons, LinearMap.add_apply, Complex.add_re]
            exact add_nonneg (hu b (by simp))
              (ihu fun c hc => hu c (List.mem_cons_of_mem _ hc))
        have he := congrArg (fun w : B.Weight => (w (R.coroot a)).re) hzero
        simp only [List.sum_cons, LinearMap.add_apply, Complex.add_re, R.pair a ha,
          LinearMap.zero_apply, Complex.zero_re] at he
        norm_num at he
        linarith [hsum t hnonneg]
      obtain ⟨b, hb, hneg⟩ := hex
      have hbpos := hpos b (List.mem_cons_of_mem _ hb)
      have hab : a + b ∈ R.positive := R.positive_add ⟨a, ha⟩ ⟨b, hbpos⟩ hneg
      -- Keep the remainder abstract so all subsequent steps use the same permutation.
      obtain ⟨u, hu⟩ : ∃ u : List B.Weight, t.Perm (b :: u) :=
        ⟨_, List.perm_cons_erase hb⟩
      have hlt : ((a + b) :: u).length < n := by
        have hlen := hu.length_eq
        simp only [List.length_cons] at ht hlen ⊢
        omega
      refine ih _ hlt ((a + b) :: u) rfl ?_ (by simp) ?_
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hcu
        · exact hab
        · exact hpos c (List.mem_cons_of_mem _ (hu.mem_iff.mpr
            (List.mem_cons_of_mem _ hcu)))
      · rw [List.sum_cons, hu.sum_eq, List.sum_cons, ← add_assoc] at hzero
        rwa [List.sum_cons]

end BMSZ.Counting.Continuation.AV.Flag.Roots
