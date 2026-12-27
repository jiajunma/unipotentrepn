import CombUnipotent.Cartans.BRootTest

/-! # Complete lists of the real and imaginary roots in Counting §8.2 -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Roots Sum

namespace RootTest

variable {T A S R : Type}

def conjugation (T A S R : Type) : SignedPerm (Axes T A S R) :=
  blocks (Lines.complexPair T,blocks (Lines.compact (S ⊕ R),1))

def SplitAxis (i : Axes T A S R) : Prop := ∃ a, i = inr (inr a)

def CompactAxis (i : Axes T A S R) : Prop := ∃ a, i = inr (inl a)

def Pair (i j : Axes T A S R) : Prop := ∃ t b, i = inl (t,b) ∧ j = inl (t,!b)

local notation "σ" => conjugation T A S R

theorem real_short (i : Axes T A S R) : Short σ 1 i ↔ SplitAxis i := by
  rw [short_iff]
  rcases i with ⟨t,_|_⟩|(a|b) <;>
    norm_num [conjugation,SplitAxis,Lines.complexPair,Lines.compact]

theorem imaginary_short (i : Axes T A S R) : Short σ (-1) i ↔ CompactAxis i := by
  rw [short_iff]
  rcases i with ⟨t,_|_⟩|(a|b) <;>
    norm_num [conjugation,CompactAxis,Lines.complexPair,Lines.compact]

private theorem swapped {i j : Axes T A S R} (hne : i ≠ j) (w : ℂ) :
    ((σ).π i = j ∧ (σ).π j = i ∧ (σ).ε i = w ∧ (σ).ε j = w) ↔ Pair i j ∧ -1 = w := by
  constructor
  · rintro ⟨rfl,_,he,_⟩
    rcases i with ⟨t,b⟩ | (a|u)
    · exact ⟨⟨t,b,rfl,rfl⟩,he⟩
    · exact (hne rfl).elim
    · exact (hne rfl).elim
  · rintro ⟨⟨t,b,rfl,rfl⟩,rfl⟩
    cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- Includes both signs between any two distinct split axes. -/
theorem real_long {i j : Axes T A S R} (hne : i ≠ j) {z : ℂ} (hz : z*z = 1) :
    Long σ 1 i j z ↔
      (SplitAxis i ∧ SplitAxis j) ∨ (Pair i j ∧ z = -1) := by
  rw [long_iff _ _ hne hz,real_short,real_short,swapped hne,one_mul,eq_comm (a := -1)]

theorem imaginary_long {i j : Axes T A S R} (hne : i ≠ j) {z : ℂ} (hz : z*z = 1) :
    Long σ (-1) i j z ↔
      (CompactAxis i ∧ CompactAxis j) ∨ (Pair i j ∧ z = 1) := by
  rw [long_iff _ _ hne hz,imaginary_short,imaginary_short,swapped hne,neg_one_mul,
    neg_inj,eq_comm (a := (1:ℂ))]

theorem no_split_imaginary (a : A) (i : Axes T A S R) (hne : inr (inr a) ≠ i)
    {z : ℂ} (hz : z*z = 1) :
    ¬Short σ (-1) (inr (inr a)) ∧ ¬Long σ (-1) (inr (inr a)) i z ∧
      ¬Long σ (-1) i (inr (inr a)) z := by
  rw [imaginary_short,imaginary_long hne hz,imaginary_long hne.symm hz]
  simp [CompactAxis,Pair]

end RootTest

end BMSZ.Counting.CartanB
