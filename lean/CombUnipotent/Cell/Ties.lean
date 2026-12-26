import CombUnipotent.Cell.Raise
import Mathlib.Order.Monotone.Basic

/-! # Exchanging the two entries of a tie without changing the initial symbol -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open scoped Classical

/-- No initial symbol entry occurs three times. -/
structure TwoRows (a : ℕ → ℤ) : Prop where
  sorted : Antitone a
  gap : ∀ i, a (i+2) < a i

def Tied (a : ℕ → ℤ) (p : ℕ → Prop) : Prop := ∀ i, p i → a i = a (i+1)

def Exchange (a : ℕ → ℤ) (d : ℕ → ℕ) (p : ℕ → Prop) : Prop :=
  ∀ i, p i → a i = a (i+1) ∧ d (i+1) < d i

variable {a : ℕ → ℤ} {p : ℕ → Prop} {d m : ℕ → ℕ} {i N : ℕ}

theorem Exchange.tied (h : Exchange a d p) : Tied a p := fun i hi ↦ (h i hi).1

def swapAt (p : ℕ → Prop) (i : ℕ) :=
  if p i then i+1 else if 0 < i ∧ p (i-1) then i-1 else i

theorem swap_left (hi : p i) : swapAt p i = i+1 := ite_eq_left hi

theorem swap_right (ha : TwoRows a) (hp : Tied a p) (hi : p i) :
    swapAt p (i+1) = i := by
  have hn : ¬p (i+1) := fun he ↦
    (ha.gap i).ne ((hp i hi).trans (hp (i+1) he)).symm
  simp [swapAt,hn,hi]

theorem swap_invol (ha : TwoRows a) (hp : Tied a p) : Function.Involutive (swapAt p) := by
  intro i
  by_cases hi : p i
  · rw [swap_left hi,swap_right ha hp hi]
  by_cases hj : 0 < i ∧ p (i-1)
  · obtain _|i := i
    · exact (lt_irrefl _ hj.1).elim
    rw [swap_right ha hp (show p i from hj.2),swap_left (show p i from hj.2)]
  · simp [swapAt,hi,hj]

def swaps (ha : TwoRows a) (hp : Tied a p) : Perm ℕ :=
  ⟨swapAt p,swapAt p,swap_invol ha hp,swap_invol ha hp⟩

theorem swap_level (hp : Tied a p) (i : ℕ) : a (swapAt p i) = a i := by
  unfold swapAt
  split
  · next he => exact (hp i he).symm
  split
  · next he => exact (hp _ he.2).trans (by rw [Nat.sub_add_cancel he.1])
  rfl

theorem swap_pair (ha : TwoRows a) (hp : Tied a p) (h : a i = a (i+1)) :
    (swapAt p i,swapAt p (i+1)) = if p i then (i+1,i) else (i,i+1) := by
  by_cases hi : p i
  · rw [ite_eq_left hi,swap_left hi,swap_right ha hp hi]
  have hn : ¬ p (i+1) := fun he ↦ (ha.gap i).ne (h.trans (hp _ he)).symm
  have hb : ¬(0 < i ∧ p (i-1)) := by
    rintro ⟨h₀,hp'⟩
    have ht := ha.gap (i-1)
    rw [show i-1+2 = i+1 by omega] at ht
    exact ht.ne ((hp _ hp').trans (by rwa [Nat.sub_add_cancel h₀])).symm
  simp only [swapAt,hi,hn,hb,Nat.add_sub_cancel,ite_false,and_false]

namespace Path
variable (x : Path a m)

def reversed (N i : ℕ) := a i = a (i+1) ∧ x.added N i < x.added N (i+1)

theorem reversed_tied (N : ℕ) : Tied a (x.reversed N) := fun _ h ↦ h.1

theorem ordered_final (ha : TwoRows a) (N : ℕ) :
    Antitone (x.value N ∘ swaps ha (x.reversed_tied N)) := by
  apply antitone_nat_of_succ_le
  intro i
  change x.value N (swapAt _ (i+1)) ≤ x.value N (swapAt _ i)
  have hp := x.reversed_tied N
  rcases lt_or_eq_of_le (ha.sorted (Nat.le_succ i)) with h|h
  · apply le_of_lt
    apply x.initial_lt
    rw [swap_level hp,swap_level hp]
    exact h
  · have he := swap_pair ha hp h.symm
    by_cases hi : x.reversed N i
    · rw [ite_eq_left hi] at he
      rw [(Prod.mk.inj he).1,(Prod.mk.inj he).2]
      have := hi.2
      unfold value
      rw [h]
      omega
    · rw [ite_eq_right hi] at he
      rw [(Prod.mk.inj he).1,(Prod.mk.inj he).2]
      have hl : ¬x.added N i < x.added N (i+1) := fun ht ↦ hi ⟨h.symm,ht⟩
      unfold value
      rw [h]
      omega

end Path
end

end BMSZ.Counting.Symbols
