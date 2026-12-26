import CombUnipotent.Cell.Truncation

/-! # Symbols of defect zero and one, including the residual signed group -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

/-- The signed Weyl factor has rank k. Defect one is used for the full
signed group, defect zero for the even signed group. -/
structure Board where
  full : Bool
  k : ℕ

namespace Board
variable (b : Board) {m : ℕ → ℕ}

/-- Subtract a common constant from both symbol rows. Before the final
sign twist the second row starts with a column of length k. -/
def entry (i : ℕ) : ℤ :=
  let j := i/2
  if i % 2 = 0 then
    -(j : ℤ) + (if b.full = false ∧ j < b.k then 1 else 0)
  else
    -(j : ℤ) - (if b.full = true ∧ b.k ≤ j then 1 else 0)

theorem even (j : ℕ) : b.entry (2*j) =
    -(j : ℤ) + (if b.full = false ∧ j < b.k then 1 else 0) := by
  simp [entry]

theorem odd (j : ℕ) : b.entry (2*j+1) =
    -(j : ℤ) - (if b.full = true ∧ b.k ≤ j then 1 else 0) := by
  simp [entry,show (2*j+1)/2 = j by omega,Nat.add_mod]

theorem twoRows : TwoRows b.entry := by
  constructor
  · apply antitone_nat_of_succ_le
    intro i
    obtain ⟨j,rfl|rfl⟩ : ∃ j, i = 2*j ∨ i = 2*j+1 := ⟨i/2,by omega⟩
    · rw [odd,even]
      split_ifs <;> omega
    · rw [show 2*j+1+1=2*(j+1) by omega,even,odd]
      cases h : b.full <;> simp <;> split <;> omega
  · intro i
    obtain ⟨j,rfl|rfl⟩ : ∃ j, i = 2*j ∨ i = 2*j+1 := ⟨i/2,by omega⟩
    · rw [show 2*j+2=2*(j+1) by omega,even,even]
      cases h : b.full <;> simp; split_ifs <;> omega
    · rw [show 2*j+1+2=2*(j+1)+1 by omega,odd,odd]
      cases h : b.full <;> simp; split_ifs <;> omega

theorem tie_even (j : ℕ) : b.entry (2*j) = b.entry (2*j+1) ↔
    (b.full = true ↔ j < b.k) := by
  rw [even,odd]
  cases h : b.full <;> simp; omega

theorem tie_odd (j : ℕ) : b.entry (2*j+1) = b.entry (2*j+1+1) ↔
    (b.full = true ∧ b.k ≤ j ∨ b.full = false ∧ j+1 < b.k) := by
  rw [show 2*j+1+1=2*(j+1) by omega,odd,even]
  cases h : b.full <;> simp <;> split <;> omega

/-- Position of column j after the sign twist (exchange and transpose).
At defect zero put the left column first also in the tied tail. -/
def left (j : ℕ) := if b.full then 2*j+1 else 2*j
def right (j : ℕ) := if b.full then 2*j else 2*j+1

def initial (j : ℕ) : ℕ := if j < b.k then 1 else 0

theorem left_entry (j : ℕ) : b.entry (b.left j) =
    (b.initial j : ℤ) - (j : ℤ) - b.full.toNat := by
  unfold left initial
  cases h : b.full <;> by_cases hj : j < b.k <;>
    simp [even,odd,h,hj,not_le.mpr]; omega

theorem right_entry (j : ℕ) : b.entry (b.right j) = -(j : ℤ) := by
  unfold right
  cases h : b.full <;> simp [even,odd,h]

theorem covers (i : ℕ) : ∃ j, i = b.left j ∨ i = b.right j := by
  refine ⟨i/2,?_⟩
  unfold left right
  split <;> omega

def L (u : ℕ → ℕ) (j : ℕ) := b.initial j + u (b.left j)
def R (u : ℕ → ℕ) (j : ℕ) := u (b.right j)

theorem read_injective {u v : ℕ → ℕ} (hl : b.L u = b.L v) (hr : b.R u = b.R v) : u = v := by
  funext i
  obtain ⟨j,rfl|rfl⟩ := b.covers i
  · exact Nat.add_left_cancel (congrFun hl j)
  · exact congrFun hr j

theorem left_decreasing (x : Path b.entry m) (n : ℕ) : Antitone (b.L (x.added n)) := by
  apply antitone_nat_of_succ_le
  intro j
  have ht : b.entry (b.left (j+1)) < b.entry (b.left j) := by
    rw [left_entry,left_entry]
    unfold initial
    split_ifs <;> omega
  have he := x.initial_lt ht n
  rw [Path.value,Path.value,left_entry,left_entry] at he
  unfold L
  omega

theorem right_decreasing (x : Path b.entry m) (n : ℕ) : Antitone (b.R (x.added n)) := by
  apply antitone_nat_of_succ_le
  intro j
  have ht : b.entry (b.right (j+1)) < b.entry (b.right j) := by
    rw [right_entry,right_entry]
    omega
  have he := x.initial_lt ht n
  rw [Path.value,Path.value,right_entry,right_entry] at he
  unfold R
  omega

end Board

end BMSZ.Counting.Symbols
