import CombUnipotent.Theory.JAMSCharacter
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NoncommRing

/-! # Conjugate transpose and the defining matrix forms -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.AdjointSpace
open BMSZ.Theory.Paper.JAMS Matrix
open scoped ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing

theorem gram_unit (f : Family) (hf : f ≠ .linear) (n : ℕ) :
    f.gram n * (f.gram n)ᴴ = 1 := by
  ext i j
  have ht : ∀ a b : Fin n, a.val + b.val + 1 = n ↔ b = a.rev := by
    intro a b
    rw [Fin.ext_iff, Fin.val_rev]
    omega
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · by_cases hij : i = j
    · subst i
      have hj := (ht j j.rev).2 rfl
      rw [Matrix.conjTranspose_apply, Matrix.one_apply_eq]
      cases f with
      | linear => exact (hf rfl).elim
      | orthogonal =>
        simp only [Family.gram, Matrix.of_apply, if_pos hj, star_one, mul_one]
      | symplectic =>
        by_cases h : j.val < n / 2
        · simp only [Family.gram, Matrix.of_apply, if_pos hj, if_pos h, star_one, mul_one]
        · simp only [Family.gram, Matrix.of_apply, if_pos hj, if_neg h, star_neg,
            star_one, neg_mul_neg, mul_one]
    · have hji : ¬ (j.val + i.rev.val + 1 = n) := by
        intro h
        have he := congrArg Fin.rev ((ht j i.rev).1 h)
        exact hij (by simpa using he)
      have hg : f.gram n j i.rev = 0 := by
        simp only [Family.gram, Matrix.of_apply, if_neg hji]
      rw [Matrix.conjTranspose_apply, hg, star_zero, mul_zero, Matrix.one_apply_ne hij]
  · intro b _ hb
    have hib : ¬ (i.val + b.val + 1 = n) := fun h => hb ((ht i b).1 h)
    have hg : f.gram n i b = 0 := by
      simp only [Family.gram, Matrix.of_apply, if_neg hib]
    rw [hg, zero_mul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem conjTranspose_skew {n : ℕ} (J A : Mat n) (hu : J * Jᴴ = 1) (h : Aᵀ * J = J * (-A)) :
    (Aᴴ)ᵀ * J = J * (-Aᴴ) := by
  have h' := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg] at h'
  change Jᴴ * (Aᴴ)ᵀ = (-Aᴴ) * Jᴴ at h'
  have hv : Jᴴ * J = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))).mp hu
  calc
    (Aᴴ)ᵀ * J = (J * Jᴴ) * (Aᴴ)ᵀ * J := by rw [hu, Matrix.one_mul]
    _ = J * (Jᴴ * (Aᴴ)ᵀ) * J := by rw [Matrix.mul_assoc J Jᴴ]
    _ = J * ((-Aᴴ) * Jᴴ) * J := by rw [h']
    _ = J * ((-Aᴴ) * (Jᴴ * J)) := by rw [Matrix.mul_assoc, Matrix.mul_assoc]
    _ = J * (-Aᴴ) := by rw [hv, Matrix.mul_one]

end BMSZ.Theory.Paper.JAMS.AdjointSpace
