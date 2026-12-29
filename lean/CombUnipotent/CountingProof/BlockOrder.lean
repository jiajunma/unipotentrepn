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

end BMSZ.Counting.DualGroup
