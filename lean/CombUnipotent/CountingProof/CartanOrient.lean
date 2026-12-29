import CombUnipotent.CountingProof.CartanWedge

/-! # The orientation choice for an even symmetric frame

Match an arbitrary normalized top wedge. A pair exchange is
available exactly in positive rank. The empty basis is unique.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open BMSZ.Orbit.Orientation

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem empty_wedge (a b : Basis (Fin 0) ℂ V) : a.det b = 1 := by
  have e : a = b := by
    ext i
    exact Fin.elim0 i
  rw [← e, a.det_self]

theorem ordered_both_signs (b : Basis (Paired n 0) ℂ V) (k : Fin n) :
    (b.reindex (orderedPairs n)).det
      ((b.reindex (flipPair k).symm).reindex (orderedPairs n)) = -1 := by
  rw [ordered_flip_det, Basis.det_self]

/-- A diagonal basis in the prescribed component, with the coordinate
change recorded even when the chosen coordinate is zero. -/
theorem orient_diagonal (C : BMSZ.ClassicalSpace V) (H : Module.End ℂ V)
    (a : Basis (Fin (2*n)) ℂ V) (ha : top (gram C a) = 1)
    (b : Basis (Paired n 0) ℂ V) (z : Fin n → ℤ)
    (hb : ∀ i, H (b i) = (pairedWeight z i : ℂ) • b i)
    (hg : ∀ i j, C.B (b i) (b j) = standardGram 1 i j) :
    ∃ (c : Basis (Paired n 0) ℂ V) (y : Fin n → ℤ),
      (∀ i, H (c i) = (pairedWeight y i : ℂ) • c i) ∧
      (∀ i j, C.B (c i) (c j) = standardGram 1 i j) ∧
      (∀ F : V [⋀^Fin (2*n)]→ₗ[ℂ] ℂ, F (c.reindex (orderedPairs n)) = F a) ∧
      (y = z ∨ ∃ k : Fin n, y = flipWeight k z) := by
  rcases unit_sign a ha (ordered_top C b hg) with h | h
  · exact ⟨b, z, hb, hg, (wedge_iff a _).mpr h, Or.inl rfl⟩
  have hn : n ≠ 0 := by
    rintro rfl
    have one := empty_wedge a (b.reindex (orderedPairs 0))
    exact (by norm_num : (1 : ℂ) ≠ -1) (one.symm.trans h)
  let k : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  refine ⟨b.reindex (flipPair k).symm, flipWeight k z, ?_, ?_, ?_, Or.inr ⟨k,rfl⟩⟩
  · intro i
    rw [Basis.reindex_apply, Equiv.symm_symm, hb, flip_pair_weight]
  · intro i j
    rw [Basis.reindex_apply, Basis.reindex_apply, Equiv.symm_symm, hg, flip_gram]
  · apply (wedge_iff a _).mpr
    rw [ordered_flip_det, h, neg_neg]

end BMSZ.Counting.DualGroup
