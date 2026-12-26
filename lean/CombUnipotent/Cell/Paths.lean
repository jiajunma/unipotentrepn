import CombUnipotent.Cell.Ties

/-! # All truncated-induction paths for a two-row symbol, with the order of the factors fixed -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open scoped Classical

variable {a : ℕ → ℤ} {m d : ℕ → ℕ} {p : ℕ → Prop} {i t : ℕ}

abbrev Choices (a : ℕ → ℤ) (d : ℕ → ℕ) := {p // Exchange a d p}

theorem Path.final (x : Path a m) (ha : TwoRows a) (h : Widths m d) (i : ℕ) :
    x.added (d 0) i = d (swapAt (x.reversed (d 0)) i) := by
  let e := swaps ha (x.reversed_tied (d 0))
  have he := x.added_at e (x.ordered_final ha _) h le_rfl (e.symm i)
  rw [e.apply_symm_apply,min_eq_right (h.sorted (Nat.zero_le _))] at he
  exact he

def recover (ha : TwoRows a) (h : Widths m d) (x : Path a m) : Choices a d :=
  ⟨x.reversed (d 0),fun i hi ↦ by
    have he := hi.2
    rw [x.final ha h,x.final ha h,swap_left hi,swap_right ha (x.reversed_tied _) hi] at he
    exact ⟨hi.1,he⟩⟩

def sample (ha : TwoRows a) (hp : Tied a p) (u : ℕ) :=
  (range u).map (swaps ha hp).toEmbedding

theorem mem_sample (ha : TwoRows a) (hp : Tied a p) {u : ℕ} :
    i ∈ sample ha hp u ↔ swapAt p i < u := by
  rw [sample,mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    change swapAt p (swapAt p j) < u
    rw [swap_invol ha hp j]
    exact mem_range.mp hj
  · exact fun h ↦ ⟨_,mem_range.mpr h,swap_invol ha hp i⟩

def realize (ha : TwoRows a) (h : Widths m d) (c : Choices a d) : Path a m where
  added t i := min t (d (swapAt c.val i))
  take t := sample ha c.prop.tied (m t)
  start := by ext; simp
  step t i := by
    simp only [addAt,mem_sample,h t]
    split <;> omega
  size t := by rw [sample,card_map,card_range]
  top t := by
    intro i hi j hj
    have he : swapAt c.val i ≤ swapAt c.val j :=
      le_of_lt ((mem_sample _ _).mp hi |>.trans_le
        (le_of_not_gt (mt (mem_sample _ _).mpr hj)))
    have hf := ha.sorted he
    rw [swap_level c.prop.tied,swap_level c.prop.tied] at hf
    have hg := h.sorted he
    exact Int.add_le_add hf (Int.ofNat_le.mpr (min_le_min_left t hg))

theorem recover_realize (ha : TwoRows a) (h : Widths m d) (c : Choices a d) :
    recover ha h (realize ha h c) = c := by
  apply Subtype.ext
  funext i
  apply propext
  change (a i = a (i+1) ∧ min (d 0) (d (swapAt c.val i)) <
    min (d 0) (d (swapAt c.val (i+1)))) ↔ c.val i
  by_cases he : a i = a (i+1)
  · have ht := swap_pair ha c.prop.tied he
    by_cases hi : c.val i
    · rw [ite_eq_left hi] at ht
      rw [(Prod.mk.inj ht).1,(Prod.mk.inj ht).2]
      have := (c.prop i hi).2
      have := h.sorted (Nat.zero_le i)
      exact ⟨fun _ ↦ hi,fun _ ↦ ⟨he,by omega⟩⟩
    · rw [ite_eq_right hi] at ht
      rw [(Prod.mk.inj ht).1,(Prod.mk.inj ht).2]
      have := h.sorted (Nat.le_succ i)
      exact ⟨fun hh ↦ (hh.2.not_ge (min_le_min_left (d 0) this)).elim,fun hh ↦ (hi hh).elim⟩
  · exact ⟨fun hh ↦ (he hh.1).elim,fun hi ↦ (he (c.prop i hi).1).elim⟩

theorem Path.take_ext {x y : Path a m} (h : x.take = y.take) : x = y := by
  have he : x.added = y.added := by
    funext t i
    induction t with
    | zero => rw [x.start,y.start]
    | succ t ih => rw [x.step,y.step,h,ih]
  cases x
  cases y
  congr

theorem realize_recover (ha : TwoRows a) (h : Widths m d) (x : Path a m) :
    realize ha h (recover ha h x) = x := by
  apply Path.take_ext
  funext t
  by_cases ht : t < d 0
  · ext i
    change i ∈ sample ha (x.reversed_tied (d 0)) (m t) ↔ i ∈ x.take t
    let e := swaps ha (x.reversed_tied (d 0))
    have he := x.take_iff e (x.ordered_final ha (d 0)) ht (e.symm i)
    rw [e.apply_symm_apply] at he
    rw [mem_sample]
    exact he.symm
  · have hz : m t = 0 := Nat.eq_zero_of_not_pos (mt (h t 0).mp ht)
    rw [card_eq_zero.mp (x.size t |>.trans hz),card_eq_zero.mp
      ((realize ha h (recover ha h x)).size t |>.trans hz)]

def choicesEquiv (ha : TwoRows a) (h : Widths m d) : Choices a d ≃ Path a m :=
  ⟨realize ha h,recover ha h,recover_realize ha h,realize_recover ha h⟩

theorem Path.final_injective (ha : TwoRows a) (h : Widths m d) :
    Function.Injective (fun x : Path a m ↦ x.added (d 0)) := by
  intro x y he
  apply (choicesEquiv ha h).symm.injective
  apply Subtype.ext
  change x.reversed (d 0) = y.reversed (d 0)
  unfold Path.reversed
  rw [show x.added (d 0) = y.added (d 0) from he]

end

end BMSZ.Counting.Symbols
