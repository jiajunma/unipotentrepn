import CombUnipotent.CountingProof.CartanJoin
import CombUnipotent.CountingProof.CartanOrder
import CombUnipotent.CountingProof.BlockShuffle

/-! # The order of the two halves in the joined flag
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open scoped Classical

theorem ordered_values {n : ℕ} (i : Fin n) :
  (orderedPairs n (.inl (.inl i))).val = i.val ∧ (orderedPairs n (.inl (.inr i))).val = 2*n-1-i.val := by
  have h1 : (orderedPairs n (.inl (.inl i))).val = i.val := rfl
  refine ⟨h1, ?_⟩
  have h2 : orderedPairs n (.inl (.inr i)) =
      (orderedPairs n (.inl (.inl i))).rev :=
    ordered_partner (n := n) (.inl (.inl i))
  have h3 := congrArg Fin.val h2
  simp only [Fin.val_rev] at h3
  omega

variable {m n : ℕ}

/-- The flag order expressed on the index set for the juxtaposed bases. -/
def flagOrder (m n : ℕ) : Paired (m+n) 0 ≃ Fin (2*m+2*n) :=
  (orderedPairs (m+n)).trans (finCongr (Nat.left_distrib 2 m n))

theorem shuffle_left (i : Paired m 0) :
    blockShuffle m n ((orderedPairs m i).castAdd (2*n)) =
      flagOrder m n (joinIndex m n 0 (.inl i)) := by
  apply Fin.ext
  rw [blockShuffle_val]
  change (if (orderedPairs m i).val < m then (orderedPairs m i).val
    else if (orderedPairs m i).val < 2*m then (orderedPairs m i).val + 2*n
    else (orderedPairs m i).val - m) = (orderedPairs (m+n) (joinIndex m n 0 (.inl i))).val
  rcases i with ((i | i) | i)
  · change _ = (orderedPairs (m+n) (.inl (.inl (i.castAdd n)))).val
    rw [(ordered_values i).1, (ordered_values (i.castAdd n)).1]
    simp only [Fin.val_castAdd]
    split_ifs <;> omega
  · change _ = (orderedPairs (m+n) (.inl (.inr (i.castAdd n)))).val
    rw [(ordered_values i).2, (ordered_values (i.castAdd n)).2]
    simp only [Fin.val_castAdd]
    split_ifs <;> omega
  · exact Fin.elim0 i

theorem shuffle_right (i : Paired n 0) :
    blockShuffle m n (Fin.natAdd (2*m) (orderedPairs n i)) =
      flagOrder m n (joinIndex m n 0 (.inr i)) := by
  apply Fin.ext
  rw [blockShuffle_val, Fin.val_natAdd]
  change _ = (orderedPairs (m+n) (joinIndex m n 0 (.inr i))).val
  rcases i with ((i | i) | i)
  · change _ = (orderedPairs (m+n) (.inl (.inl (Fin.natAdd m i)))).val
    rw [(ordered_values i).1, (ordered_values (Fin.natAdd m i)).1, Fin.val_natAdd]
    split_ifs <;> omega
  · change _ = (orderedPairs (m+n) (.inl (.inr (Fin.natAdd m i)))).val
    rw [(ordered_values i).2, (ordered_values (Fin.natAdd m i)).2, Fin.val_natAdd]
    split_ifs <;> omega
  · exact Fin.elim0 i

end BMSZ.Counting.DualGroup
