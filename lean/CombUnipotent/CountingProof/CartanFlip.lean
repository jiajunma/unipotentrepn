import CombUnipotent.CountingProof.CartanPaired

/-! # One exchange of a hyperbolic pair in a symmetric Gram basis

Exchanging the vectors negates exactly one diagonal coordinate.
-/

namespace BMSZ.Counting.DualGroup

noncomputable section

open scoped Classical

variable {n : ℕ}

/-- Exchange the two vectors in the pair indexed by `k`. -/
def flipPair (k : Fin n) : Equiv.Perm (Paired n 0) :=
  Equiv.swap (.inl (.inl k)) (.inl (.inr k))

/-- Negate the weight at `k` and leave all other weights unchanged. -/
def flipWeight (k : Fin n) (z : Fin n → ℤ) (i : Fin n) : ℤ :=
  if i = k then -z i else z i

theorem flip_pair_weight (k : Fin n) (z : Fin n → ℤ) (i : Paired n 0) :
    pairedWeight z (flipPair k i) = pairedWeight (flipWeight k z) i := by
  rcases i with ((i | i) | i)
  · by_cases h : i = k
    · subst i
      simp [flipPair, Equiv.swap_apply_def, pairedWeight, flipWeight]
    · simp [flipPair, Equiv.swap_apply_def, pairedWeight, flipWeight, h, Ne.symm h]
  · by_cases h : i = k
    · subst i
      simp [flipPair, Equiv.swap_apply_def, pairedWeight, flipWeight]
    · simp [flipPair, Equiv.swap_apply_def, pairedWeight, flipWeight, h, Ne.symm h]
  · exact Fin.elim0 i

theorem flip_partner (k : Fin n) (i : Paired n 0) :
    partner (flipPair k i) = flipPair k (partner i) := by
  rcases i with ((i | i) | i)
  · by_cases h : i = k
    · subst i
      simp [flipPair, Equiv.swap_apply_def, partner]
    · simp [flipPair, Equiv.swap_apply_def, partner, h, Ne.symm h]
  · by_cases h : i = k
    · subst i
      simp [flipPair, Equiv.swap_apply_def, partner]
    · simp [flipPair, Equiv.swap_apply_def, partner, h, Ne.symm h]
  · exact Fin.elim0 i

theorem flip_gram (k : Fin n) (i j : Paired n 0) :
    standardGram 1 (flipPair k i) (flipPair k j) = standardGram 1 i j := by
  -- In the symmetric case every coefficient is one.
  have hc (a : Paired n 0) : coefficient 1 a = 1 := by
    rcases a with ((a | a) | a) <;> rfl
  simp only [standardGram, flip_partner, (flipPair k).injective.eq_iff, hc]

end

end BMSZ.Counting.DualGroup
