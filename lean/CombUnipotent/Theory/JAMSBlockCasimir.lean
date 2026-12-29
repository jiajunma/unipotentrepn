import CombUnipotent.Theory.JAMSSignedContraction
import CombUnipotent.Theory.JAMSBlockProducts
import CombUnipotent.Theory.JAMSBlockProductsProofs
import CombUnipotent.Theory.JAMSBlockProductsIdentities

/-! # Ordered products inside one block and across two disjoint blocks -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal

open Finset

variable {ι P Q A : Type} [DecidableEq ι] [Fintype P] [Fintype Q] [Ring A] [Algebra ℂ A]

/-- Partial trace in the given order of the matrix indices. -/
def blockSum (E : ι → ι → A) (a : P → ι) : A := ∑ i, E (a i) (a i)

variable {E : ι → ι → A}

theorem reversed_minor (h : Minors (unshift E)) (i j : ι) :
    E i j * E j i = (unshift E i i * unshift E j j + unshift E i i) +
      if i = j then (1 / 4 : ℂ) • (1 : A) else 0 := by
  by_cases he : i = j
  · subst j
    simpa only [unshift, if_true] using diagonal_quarter (E i i)
  have hm := h i j j i
  rw [if_pos rfl, if_neg he, sub_zero] at hm
  rw [if_neg he, add_zero, add_comm (_ * _)]
  have hx := sub_eq_iff_eq_add.mp hm
  simpa only [unshift, if_neg he, if_neg (Ne.symm he), sub_zero] using hx

theorem sum_reversed_minors (h : Minors (unshift E)) (a : P → ι) (b : Q → ι) :
    (∑ i, ∑ j, E (a i) (b j) * E (b j) (a i)) =
      (blockSum E a - ((Fintype.card P : ℂ) / 2) • (1 : A)) *
        (blockSum E b - ((Fintype.card Q : ℂ) / 2) • (1 : A)) +
      (Fintype.card Q : ℂ) • (blockSum E a - ((Fintype.card P : ℂ) / 2) • (1 : A)) +
      ∑ i, ∑ j, if a i = b j then (1 / 4 : ℂ) • (1 : A) else 0 := by
  simp_rw [reversed_minor h]
  have hs (i : P) := sum_add_distrib (s := univ)
    (f := fun j ↦ unshift E (a i) (a i) * unshift E (b j) (b j) + unshift E (a i) (a i))
    (g := fun j ↦ if a i = b j then (1 / 4 : ℂ) • (1 : A) else 0)
  simp_rw [hs]
  rw [sum_add_distrib, rectangle_product (fun i ↦ unshift E (a i) (a i))
    (fun j ↦ unshift E (b j) (b j))]
  simp only [unshift, if_true, remove_halves, blockSum]

theorem block_casimir (h : Minors (unshift E)) (a : P → ι) (ha : Function.Injective a) :
    (∑ i, ∑ j, E (a i) (a j) * E (a j) (a i)) =
      blockSum E a * blockSum E a -
        ((Fintype.card P : ℂ) * (Fintype.card P - 1 : ℂ) / 4) • (1 : A) := by
  classical
  rw [sum_reversed_minors h, indexed_diagonal a ha, diagonal_quarters]
  exact block_polynomial _ _

theorem opposite_product (h : Minors (unshift E)) (a : P → ι) (b : Q → ι)
    (hab : ∀ i j, a i ≠ b j) (ht : blockSum E b = -blockSum E a) :
    (∑ i, ∑ j, E (a i) (b j) * E (b j) (a i)) =
      -((blockSum E a - ((Fintype.card P : ℂ) / 2) • (1 : A)) *
        (blockSum E a - ((Fintype.card Q : ℂ) / 2) • (1 : A))) := by
  rw [sum_reversed_minors h, rectangle_diagonal a b hab, add_zero, ht]
  exact cross_polynomial _ _ _

end BMSZ.Theory.Paper.JAMS.Minimal
