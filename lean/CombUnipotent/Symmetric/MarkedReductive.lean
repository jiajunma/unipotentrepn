import CombUnipotent.Symmetric.MarkedRootAction

/-! # The radical of the full endomorphism Lie algebra -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (B : Basis (Fin n) K V) {I : LieIdeal K (End K V)} {i j : Fin n}

theorem ideal_extract {f : End K V} (hf : f ∈ I) (h : i ≠ j) (he : entry B f i j ≠ 0) :
    matrixUnit B i j ∈ I := by
  have hz := lie_mem_left K _ I _ (proj B j) (lie_mem_right K _ I (proj B i) _ hf)
  have hm := I.add_mem hz (lie_mem_right K _ I (proj B i) _ hz)
  rw [isolate B h] at hm
  have hn : 2 * entry B f i j ≠ 0 := mul_ne_zero two_ne_zero he
  simpa only [inv_smul_smul₀ hn] using! I.smul_mem (2 * entry B f i j)⁻¹ hm

theorem ideal_opposite (h : i ≠ j) (he : matrixUnit B i j ∈ I) : matrixUnit B j i ∈ I := by
  have hd := lie_mem_right K _ I (matrixUnit B j i) _ he
  rw [opposite_bracket] at hd
  have hm := lie_mem_left K _ I _ (matrixUnit B j i) hd
  rw [diagonal_bracket B h.symm] at hm
  simpa only [inv_smul_smul₀ (two_ne_zero : (2 : K) ≠ 0)] using! I.smul_mem (2 : K)⁻¹ hm

theorem ideal_offdiag (hs : IsSolvable I) {f : End K V} (hf : f ∈ I) (h : i ≠ j) :
    entry B f i j = 0 := by
  by_contra e
  have he := ideal_extract B hf h e
  exact h (unit_antisymm B I.toLieSubalgebra hs i j he (ideal_opposite B h he))

theorem solvable_le_diagonal (hs : IsSolvable I) {f : End K V} (hf : f ∈ I) :
    f ∈ diagonalLie B := by
  intro j
  refine ⟨entry B f j j, B.repr.injective (Finsupp.ext fun i ↦ ?_)⟩
  by_cases h : i = j
  · subst i
    simp [entry]
  · change entry B f i j = _
    rw [ideal_offdiag B hs hf h]
    simp [h]

include B in
theorem solvable_le_center (hs : IsSolvable I) : I ≤ center K (End K V) := by
  intro f hf a
  apply entry_ext B
  intro i j
  rw [entry_zero]
  by_cases h : i = j
  · subst j
    let d : diagonalLie B := ⟨f, solvable_le_diagonal B hs hf⟩
    change entry B ⁅a, d.val⁆ i i = 0
    rw [entry_lie, entry_mul_diagonal, entry_diagonal_mul, mul_comm, sub_self]
  · exact ideal_offdiag B hs (lie_mem_right K _ I a f hf) h

theorem endomorphism_reductive [FiniteDimensional K V] :
    radical K (End K V) = center K (End K V) :=
  le_antisymm (solvable_le_center (Module.finBasis K V) inferInstance) (center_le_radical K _)

end BMSZ.Counting.Symmetric.Marked.Cartan
