import CombUnipotent.CountingProof.CartanPaired

/-! # Reindex the symmetric Gram basis in the flag order of (6.7)

Ordering the second half backwards puts the partners on the antidiagonal.
-/

namespace BMSZ.Counting.DualGroup

noncomputable section

open scoped Classical

/-- List the first vectors in increasing order and their partners in reverse order. -/
def orderedPairs (n : ℕ) : Paired n 0 ≃ Fin (2 * n) :=
  let reverse : Fin n ≃ Fin n := Fin.revPerm
  (Equiv.sumEmpty (Fin n ⊕ Fin n) (Fin 0)).trans
    ((Equiv.sumCongr (Equiv.refl (Fin n)) reverse).trans
      (finSumFinEquiv.trans (finCongr (two_mul n).symm)))

variable {n : ℕ}

/-- Exchanging partners reverses the global index. -/
theorem ordered_partner (i : Paired n 0) :
    orderedPairs n (partner i) = (orderedPairs n i).rev := by
  rcases i with ((i | i) | i)
  · apply Fin.ext
    change n + i.rev.val = (Fin.cast (two_mul n).symm (Fin.castAdd n i)).rev.val
    simp only [Fin.rev, Fin.cast, Fin.castAdd, Fin.castLE]
    omega
  · apply Fin.ext
    change i.val = (Fin.cast (two_mul n).symm (Fin.natAdd n i.rev)).rev.val
    simp only [Fin.rev, Fin.cast, Fin.natAdd]
    omega
  · exact Fin.elim0 i

/-- In this order the symmetric Gram matrix has ones on the antidiagonal. -/
theorem ordered_gram (i j : Paired n 0) :
    standardGram 1 i j = if (orderedPairs n i).rev = orderedPairs n j then 1 else 0 := by
  have hc : coefficient 1 i = 1 := by
    rcases i with ((i | i) | i) <;> rfl
  simp [standardGram, hc, ← ordered_partner]

end

end BMSZ.Counting.DualGroup
