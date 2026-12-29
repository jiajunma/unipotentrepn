import CombUnipotent.CountingProof.CartanFlip
import CombUnipotent.CountingProof.CartanOrder
import CombUnipotent.Orbit.TopChange

/-! # The normalized top wedge of an even orthogonal diagonal frame

The flag order gives norm one for the corrected determinant. A
single pair exchange changes the sign of the top wedge.
-/

noncomputable section

open Module BMSZ.Orbit.Orientation
open scoped Classical

namespace BMSZ.Counting.DualGroup

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem ordered_top (C : BMSZ.ClassicalSpace V) (b : Basis (Paired n 0) ℂ V)
    (hg : ∀ i j, C.B (b i) (b j) = standardGram 1 i j) :
    top (gram C (b.reindex (orderedPairs n))) = 1 := by
  -- The ordered basis has the antidiagonal Gram matrix.
  have hgram : gram C (b.reindex (orderedPairs n)) = anti (2 * n) := by
    ext i j
    simp [gram, anti, Basis.reindex_apply, hg, ordered_gram]
  rw [hgram, flag_unit]

theorem ordered_flip_det (b : Basis (Paired n 0) ℂ V) (a : Basis (Fin (2*n)) ℂ V)
    (k : Fin n) :
    a.det ((b.reindex (flipPair k).symm).reindex (orderedPairs n)) =
      -a.det (b.reindex (orderedPairs n)) := by
  let p : Paired n 0 := .inl (.inl k)
  let q : Paired n 0 := .inl (.inr k)
  let o := orderedPairs n
  have hpq : o p ≠ o q := o.injective.ne (by simp [p, q])
  -- Transport the transposition to the ordered index set.
  have hflip :
      ⇑((b.reindex (flipPair k).symm).reindex o) =
        ⇑(b.reindex o) ∘ Equiv.swap (o p) (o q) := by
    funext i
    obtain ⟨j, rfl⟩ := o.surjective i
    simp only [Function.comp_apply, Basis.reindex_apply, Equiv.symm_symm,
      o.injective.swap_apply, Equiv.symm_apply_apply]
    rfl
  rw [hflip]
  exact AlternatingMap.map_swap _ _ hpq

end BMSZ.Counting.DualGroup

end
