import CombUnipotent.Symmetric.MarkedReflections

/-!
# Twice the imaginary root correction in Counting (4.2)

Each positive imaginary root occurs with coefficient +1 or −1 according
to compactness. We keep the predicate arbitrary. In particular the resulting
congruences apply for every choice of which imaginary roots are compact.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Finset
open scoped Classical

variable {n : ℕ} (x : Marked n) (u : Bool) (o : S n)
  (C : Fin n → Fin n → Prop) (i j : Fin n)

def rootEntry (i j k : Fin n) : ℤ :=
  (if i = k then 1 else 0) - (if j = k then 1 else 0)

def rootCoeff (i j : Fin n) : ℤ :=
  if x.positive u o i j then if C i j then -1 else 1 else 0

/-- The full root sum in the doubled weight lattice. -/
def delta2 (k : Fin n) : ℤ :=
  ∑ i, ∑ j, x.rootCoeff u o C i j * rootEntry i j k

def contribution (i j : Fin n) : ℤ :=
  x.rootCoeff u o C i j - x.rootCoeff u o C j i

theorem delta2_sum (k : Fin n) :
    x.delta2 u o C k = ∑ j, x.contribution u o C k j := by
  unfold delta2 contribution rootEntry
  simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero]
  congr 1
  · rw [sum_comm]
    simp
  · simp

theorem contribution_swap :
    x.contribution u o C j i = -x.contribution u o C i j :=
  (neg_sub _ _).symm

theorem imaginary_symm (h : x.imaginary u i j) : x.imaginary u j i :=
  (x.linked_symm u (i := i) (j := j) (.inr h)).resolve_left h.1.symm

theorem contribution_zero (h : ¬x.imaginary u i j) : x.contribution u o C i j = 0 := by
  have hj : ¬x.imaginary u j i := fun e ↦ h (x.imaginary_symm u _ _ e)
  simp [contribution, rootCoeff, positive, h, hj]

theorem contribution_unit (h : x.imaginary u i j) :
    x.contribution u o C i j = 1 ∨ x.contribution u o C i j = -1 := by
  have h' := x.imaginary_symm u _ _ h
  rcases lt_or_gt_of_ne (o.injective.ne h.1) with he | he
  · by_cases hc : C i j <;> simp [contribution, rootCoeff, positive, h, h', he, he.not_gt, hc]
  · by_cases hc : C j i <;> simp [contribution, rootCoeff, positive, h, h', he, he.not_gt, hc]

theorem linear_entry :
    x.delta2 false o C i = x.contribution false o C i (x.partner i) := by
  rw [delta2_sum, sum_eq_single (x.partner i)]
  · intro k _ hk
    exact x.contribution_zero _ _ _ _ _ fun h ↦ hk ((x.linear_iff _ _).mp h).2.symm
  · simp

theorem linear_delta :
    x.delta2 false o C (x.partner i) = -x.delta2 false o C i ∧
      (if x.partner i = i then x.delta2 false o C i = 0
       else x.delta2 false o C i = 1 ∨ x.delta2 false o C i = -1) := by
  rw [linear_entry, linear_entry, x.twice i]
  refine ⟨x.contribution_swap _ _ _ _ _, ?_⟩
  split
  · next h => simp [h, contribution]
  · next h => exact x.contribution_unit _ _ _ _ _ ((x.linear_iff _ _).mpr ⟨Ne.symm h, rfl⟩)

end BMSZ.Counting.Symmetric.Marked
