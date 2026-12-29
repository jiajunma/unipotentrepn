import CombUnipotent.Theory.JAMSReflectedEntries
import CombUnipotent.Theory.JAMSStarForm
import Mathlib.Tactic.Ring

/-! # Multiplication by the Gram matrix and diagonal commutators -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem gram_mul_entry {f : Family} {n : ℕ} (A : Mat n) (i j : Fin n) :
    (f.gram n * A) i j = gramSign f i * A i.rev j := by
  calc
    (f.gram n * A) i j = ∑ k : Fin n, f.gram n i k * A k j := by
      rw [Matrix.mul_apply]
    _ = f.gram n i i.rev * A i.rev j := by
      apply Finset.sum_eq_single i.rev
      · intro b _ hb
        rw [gram_entry (f := f) i b, if_neg hb, zero_mul]
      · intro h
        exact (h (Finset.mem_univ i.rev)).elim
    _ = gramSign f i * A i.rev j := by
      rw [gram_entry (f := f) i i.rev, if_pos rfl]

theorem mul_gram_entry {f : Family} {n : ℕ} (A : Mat n) (i j : Fin n) :
    (A * f.gram n) i j.rev = A i j * gramSign f j := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · simp [gram_entry]
  · intro k hk hkj
    rw [gram_entry]
    have h : j.rev ≠ k.rev := by
      intro h'
      have h'' : j = k := by
        have h''' := congrArg Fin.rev h'
        simpa using h'''
      exact hkj h''.symm
    simp [h]
  · intro h
    exact (h (Finset.mem_univ j)).elim

theorem diagonal_skew_of_rev {f : Family} {n : ℕ} {d : Fin n → ℂ} (hd : ∀ i, d i.rev = -d i) :
    Matrix.diagonal d ∈ skewAdjointMatricesLieSubalgebra (f.gram n) := by
  rw [AdjointSpace.mem_skew_iff, Matrix.diagonal_transpose, Matrix.mul_neg]
  apply Matrix.ext
  intro i j
  rw [Matrix.diagonal_mul, Matrix.neg_apply, Matrix.mul_diagonal]
  simp only [gram_entry]
  split_ifs with h
  · subst j
    rw [hd i]
    ring
  · ring

theorem diagonal_bracket_entry {f : Family} {n : ℕ} (x y : f.Lie n) (hy : y.val.IsDiag) (i j : Fin
    n) :
    (⁅x,y⁆ : f.Lie n).val i j = (y.val j j - y.val i i) * x.val i j := by
  change (x.val * y.val - y.val * x.val) i j = (y.val j j - y.val i i) * x.val i j
  conv_lhs =>
    rw [← hy.diagonal_diag]
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diag_apply]
  ring

theorem matrix_bracket_apply {f : Family} {n : ℕ} (x y : f.Lie n) (i j : Fin n) :
    (⁅x,y⁆ : f.Lie n).val i j = ∑ k, (x.val i k * y.val k j - y.val i k * x.val k j) := by
  change (x.val * y.val - y.val * x.val) i j = _
  simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_sub_distrib]

end BMSZ.Theory.Paper.JAMS.Family
