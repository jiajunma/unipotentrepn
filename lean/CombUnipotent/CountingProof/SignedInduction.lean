import CombUnipotent.CountingProof.WeylCharacters

/-! # Generation by permutations and single sign changes -/

noncomputable section

namespace BMSZ.Counting.DualGroup

open Module SignedPerm
open scoped Classical

variable {n : ℕ}

theorem signed_induction (P : SignedPerm (Fin n) → Prop)
    (perm : ∀ e, P (permute e)) (step : ∀ g i, P g → P (g * SignedPerm.flip i))
    (g : SignedPerm (Fin n)) : P g := by
  -- A second flip at the same coordinate restores the original signs.
  have flip_sq (i : Fin n) : SignedPerm.flip i * SignedPerm.flip i = (1 : SignedPerm (Fin n)) := by
    refine SignedPerm.ext ?_ ?_
    · change (1 : Equiv.Perm (Fin n)) * 1 = 1
      exact one_mul _
    · funext j
      rw [mul_sign, one_sign]
      exact (SignedPerm.flip i).sq j
  -- Induct on a finite set containing every negative coordinate.
  have aux (s : Finset (Fin n)) (g : SignedPerm (Fin n))
      (h : ∀ j, j ∉ s → g.ε j = 1) : P g := by
    induction s using Finset.induction_on generalizing g with
    | empty =>
      have hg : g = permute g.π := by
        refine SignedPerm.ext rfl ?_
        funext j
        exact h j (Finset.notMem_empty j)
      rw [hg]
      exact perm _
    | @insert i s _hi ih =>
      rcases g.signs i with hp | hn
      · apply ih g
        intro j hj
        by_cases hji : j = i
        · exact hji.symm ▸ hp
        · exact h j (by simp [hji, hj])
      · have hg : P (g * SignedPerm.flip i) := by
          apply ih
          intro j hj
          rw [mul_sign]
          change g.ε j * (if j = i then -1 else 1) = 1
          by_cases hji : j = i
          · subst j
            simp [hn]
          · rw [ite_eq_right hji, mul_one]
            exact h j (by simp [hji, hj])
        have hback := step (g * SignedPerm.flip i) i hg
        rw [mul_assoc, flip_sq, mul_one] at hback
        exact hback
  exact aux Finset.univ g (by simp)

end BMSZ.Counting.DualGroup

end
