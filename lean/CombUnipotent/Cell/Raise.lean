import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Int.Basic
import Mathlib.GroupTheory.Perm.Basic

/-! # Raising the largest entries of a two-row symbol -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

/-- At a tie either subset of the required size can be chosen. -/
def Largest (f : ℕ → ℤ) (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∉ s, f j ≤ f i

def addAt (s : Finset ℕ) (i : ℕ) : ℕ := if i ∈ s then 1 else 0

/-- The position in a row never changes. We record the number of boxes
added at each position, before transposing and exchanging the two rows. -/
structure Path (a : ℕ → ℤ) (m : ℕ → ℕ) where
  added : ℕ → ℕ → ℕ
  take : ℕ → Finset ℕ
  start : added 0 = fun _ ↦ 0
  step : ∀ t i, added (t+1) i = added t i + addAt (take t) i
  size : ∀ t, (take t).card = m t
  top : ∀ t, Largest (fun i ↦ a i + (added t i : ℤ)) (take t)

variable {a : ℕ → ℤ} {m d : ℕ → ℕ} {u v i j N : ℕ}

def Widths (m d : ℕ → ℕ) : Prop := ∀ t i, i < m t ↔ t < d i

theorem Widths.sorted (h : Widths m d) : Antitone d := by
  intro i j hij
  by_contra! hn
  exact (lt_irrefl _ ((h (d i) i).mp (hij.trans_lt ((h (d i) j).mpr hn))))

namespace Path

variable (x : Path a m)

def value (t i : ℕ) := a i + (x.added t i : ℤ)

theorem value_step (t i : ℕ) :
    x.value (t+1) i = x.value t i + (addAt (x.take t) i : ℤ) := by
  simp [value,x.step]; omega

theorem persists (h : x.value u i < x.value u j) (hu : u ≤ v) :
    x.value v i < x.value v j := by
  induction v,hu using Nat.le_induction with
  | base => exact h
  | succ v _ ih =>
    rw [value_step,value_step]
    have hn : i ∈ x.take v → j ∈ x.take v := fun hi ↦ by
      by_contra hj
      exact ih.not_ge (x.top v i hi j hj)
    unfold addAt
    by_cases hi : i ∈ x.take v
    · simp only [hi,hn hi,ite_true]; omega
    · simp only [hi,ite_false]; split <;> omega

theorem initial_lt (h : a i < a j) (v : ℕ) : x.value v i < x.value v j := by
  apply x.persists (u := 0) _ (Nat.zero_le v)
  simpa [value,x.start] using h

theorem ordered_take (e : Perm ℕ) (hs : Antitone (x.value N ∘ e))
    (ht : u < N) (hij : i ≤ j) (hj : e j ∈ x.take u) : e i ∈ x.take u := by
  by_contra hi
  have hb : x.value u (e i) ≤ x.value u (e j) := x.top u _ hj _ hi
  have hc : x.value (u+1) (e i) < x.value (u+1) (e j) := by
    rw [value_step,value_step]
    simp [addAt,hi,hj]
    omega
  exact (x.persists hc ht).not_ge (hs hij)

theorem take_iff (e : Perm ℕ) (hs : Antitone (x.value N ∘ e)) (ht : u < N) (i : ℕ) :
    e i ∈ x.take u ↔ i < m u := by
  rw [← x.size u]
  constructor
  · intro hi
    have he : (range (i+1)).map e.toEmbedding ⊆ x.take u := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
      exact x.ordered_take e hs ht (Nat.le_of_lt_succ (mem_range.mp hj)) hi
    simpa only [card_map,card_range,Nat.succ_le_iff] using card_le_card he
  · intro hi
    by_contra he
    have hh : x.take u ⊆ (range i).map e.toEmbedding := by
      intro y hy
      obtain ⟨j,rfl⟩ := e.surjective y
      exact mem_map.mpr ⟨j,mem_range.mpr (lt_of_not_ge (fun hj ↦
        he (x.ordered_take e hs ht hj hy))),rfl⟩
    have := card_le_card hh
    rw [card_map,card_range] at this
    omega

theorem added_at (e : Perm ℕ) (hs : Antitone (x.value N ∘ e))
    (h : Widths m d) (hu : u ≤ N) (i : ℕ) : x.added u (e i) = min u (d i) := by
  induction u with
  | zero => simp [x.start]
  | succ u ih =>
    simp only [step,ih (by omega),addAt,x.take_iff e hs hu,h u i]
    split <;> omega

end Path

end BMSZ.Counting.Symbols
