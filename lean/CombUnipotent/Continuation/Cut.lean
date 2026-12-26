import CombUnipotent.Continuation.Blocks

/-! # Multiplicity comparison before and after the associated variety cutoff -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

variable [Finite G] {L C : Type} [Fintype L] [Fintype C]
  {X : Type} [AddCommGroup X] [Module ℂ X]
  [FiniteDimensional ℂ X]
  {S : Resolution G L} {A : L → Prop}
  {ρ : Representation ℂ G V} {τ : Representation ℂ G X}

/-- The cell filtration and its restriction to the cells with special
orbit in the prescribed closed set. The one-way implication is the
support bound coming from Proposition 4.10, without Conjecture 4.14. -/
structure Cut (S : Resolution G L) (A : L → Prop) (C : Type) [Fintype C]
    (ρ : Representation ℂ G V) (τ : Representation ℂ G X) where
  cells : C → FDRep ℂ G
  special : C → L
  total : ByCells ρ cells
  slice : ByCells τ (fun c : {c // A (special c)} ↦ cells c.val)
  below (c : C) (l : L) : A (special c) → S.mult (realize (cells c)) l ≠ 0 → A l

namespace Cut
variable (D : Cut S A C ρ τ)

def Compatible : Prop :=
  ∀ c l, S.mult (realize (D.cells c)) l ≠ 0 → (A (D.special c) ↔ A l)

theorem slice_eq (l : L) :
    S.mult τ l = ∑ c with A (D.special c), S.mult (realize (D.cells c)) l := by
  rw [D.slice.mult S]
  exact (sum_subtype _ (p := fun c ↦ A (D.special c)) (by simp)
    (fun c ↦ S.mult (realize (D.cells c)) l)).symm

include D in
theorem prop_5_2 {l : L} (h : ¬ A l) : S.mult τ l = 0 := by
  rw [D.slice_eq]
  exact sum_eq_zero fun c hc ↦ by
    by_contra hn
    exact h (D.below c l (mem_filter.mp hc).2 hn)

variable [FiniteDimensional ℂ V]

include D in
theorem mult_le (l : L) : S.mult τ l ≤ S.mult ρ l := by
  rw [D.slice_eq,D.total.mult S]
  exact sum_le_sum_of_subset (filter_subset _ _)

theorem mult_eq (h : D.Compatible) {l : L} (hl : A l) : S.mult τ l = S.mult ρ l := by
  rw [D.slice_eq,D.total.mult S]
  exact sum_filter_of_ne fun c _ hc ↦ (h c l hc).mpr hl

end Cut

end BMSZ.Counting.Continuation
