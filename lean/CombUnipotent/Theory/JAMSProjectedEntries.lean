import CombUnipotent.Theory.JAMSProjectedUnits
import Mathlib.Tactic.NormNum

/-! # Entries and diagonal action of the projected units -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic

theorem gram_sign_pair {f : Family} {n : ℕ} (hc : classicalSize f n) (i : Fin n) :
    gramSign f i * gramSign f i.rev = formSymmetry f := by
  have h := gram_sign_sq hc i
  rcases hc with rfl | ⟨rfl, hn⟩
  · simp [formSymmetry, orthogonal_sign]
  · rw [symplectic_sign hn i, mul_neg, h]
    simp [formSymmetry]

theorem unit_diagonal_bracket {n : ℕ} (k i j : Fin n) :
    Matrix.single k k (1 : ℂ) * Matrix.single i j 1 - Matrix.single i j 1 * Matrix.single k k 1
      = ((if i = k then 1 else 0) - (if j = k then 1 else 0) : ℂ) • Matrix.single i j (1 : ℂ) := by
  rw [matrix_unit_product, matrix_unit_product]
  by_cases hik : i = k
  · subst i
    by_cases hjk : j = k
    · subst j
      simp
    · simp [hjk]
  · by_cases hjk : j = k
    · subst j
      simp [hik, Ne.symm hik]
    · simp [hik, hjk, Ne.symm hik, Ne.symm hjk]

theorem double_reverse_index {n : ℕ} {i j : Fin n} (hi : i = i.rev) (hj : j = j.rev) :
    i = j := by
  apply Fin.ext
  have h1 := congrArg Fin.val hi
  have h2 := congrArg Fin.val hj
  rw [Fin.val_rev] at h1 h2
  omega

theorem opposite_factor_values (f : Family) {n : ℕ} (i j : Fin n) :
    oppositeFactor f i j = 1 ∨ oppositeFactor f i j = 0 ∨ oppositeFactor f i j = 2 := by
  by_cases hji : j = i.rev <;> by_cases hf : f = Family.orthogonal <;>
    norm_num [oppositeFactor, formSymmetry, hji, hf]

theorem projected_weight_reverse {n : ℕ} (k i j : Fin n) :
    projectedWeight k j i = -projectedWeight k i j := by
  unfold projectedWeight
  rw [neg_sub]

end BMSZ.Theory.Paper.JAMS.Family
