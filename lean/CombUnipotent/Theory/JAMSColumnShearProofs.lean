import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.NoncommRing

/-! # Pivots and column operations over a division ring -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Elimination
open Matrix

theorem pivot_outside {ι R : Type} [Fintype ι] [DecidableEq ι] [DivisionRing R]
    (A B : Matrix ι ι R) (h : B * A = 1) (i : ι) (s : Finset ι) (hi : i ∉ s)
    (hs : ∀ j ∈ s, ∀ k, k ≠ j → A k j = 0) :
    ∃ k, k ∉ s ∧ A k i ≠ 0 := by
  have hii : (B * A) i i = 1 := by
    rw [h, Matrix.one_apply, if_pos rfl]
  have hex : ∃ k, B i k * A k i ≠ 0 := by
    by_contra hn
    have hz : (B * A) i i = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_contra hk
      exact hn ⟨k, hk⟩
    exact one_ne_zero (hii.symm.trans hz)
  obtain ⟨k, hk⟩ := hex
  have hb : B i k ≠ 0 := by
    intro hb
    exact hk (by rw [hb, zero_mul])
  have ha : A k i ≠ 0 := by
    intro ha
    exact hk (by rw [ha, mul_zero])
  refine ⟨k, ?_, ha⟩
  intro hks
  have hik : i ≠ k := by
    intro he
    exact hi (he.symm ▸ hks)
  have hikzero : (B * A) i k = 0 := by
    rw [h, Matrix.one_apply, if_neg hik]
  have hsingle : (B * A) i k = B i k * A k k := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_single k
    · intro j _ hj
      rw [hs k hks j hj, mul_zero]
    · intro hn
      exact (hn (Finset.mem_univ k)).elim
  have hkk : A k k = 0 := by
    exact (mul_eq_zero.mp (hsingle.symm.trans hikzero)).resolve_left hb
  have hcol : ∀ j, A j k = 0 := by
    intro j
    by_cases hj : j = k
    · subst j
      exact hkk
    · exact hs k hks j hj
  have hzero : (B * A) k k = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [hcol j, mul_zero]
  have hone : (B * A) k k = 1 := by
    rw [h, Matrix.one_apply, if_pos rfl]
  exact one_ne_zero (hone.symm.trans hzero)

theorem shear_preserves {ι R : Type} [Fintype ι] [DecidableEq ι] [DivisionRing R] (i j : ι)
    (v : ι → R) (A : Matrix ι ι R) (hj : A i j = 0) (k : ι) :
    ((1 + (Matrix.of fun r j ↦ if j = i then v r else (0 : R))) * A) k j = A k j := by
  rw [add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_zero]
  · exact add_zero _
  · intro l _
    rw [Matrix.of_apply]
    by_cases h : l = i
    · subst l
      rw [hj, mul_zero]
    · rw [if_neg h, zero_mul]

end BMSZ.Theory.Paper.JAMS.Elimination
