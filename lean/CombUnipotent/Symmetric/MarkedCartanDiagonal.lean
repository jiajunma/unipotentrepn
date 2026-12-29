import CombUnipotent.Symmetric.MarkedCartanBasis
import CombUnipotent.Symmetric.MarkedDiagonalLie

/-! # Classification of Cartan subalgebras of the full endomorphism algebra -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (H : LieSubalgebra K (End K V))

theorem cartan_eq_of_le (D : LieSubalgebra K (End K V))
    [D.IsCartanSubalgebra] [H.IsCartanSubalgebra] (h : D ≤ H) : H = D := by
  apply le_antisymm _ h
  intro a ha
  rw [zero_root]
  exact fun d ↦ (zero_root H a).mp ha ⟨d.val, h d.property⟩

theorem diagonal_of_cartan [H.IsCartanSubalgebra] :
    ∃ B : Basis (Fin (finrank K V)) K V, H = diagonalLie B := by
  obtain ⟨B, hB⟩ := parts_basis H
  haveI := diagonal_isCartan B
  refine ⟨B, cartan_eq_of_le H (diagonalLie B) ?_⟩
  intro z hz
  apply (centralizer_iff H z).mpr
  exact fun s h hs ↦ diagonal_commute B (hB s h hs) hz

theorem cartan_iff_diagonal :
    H.IsCartanSubalgebra ↔ ∃ B : Basis (Fin (finrank K V)) K V, H = diagonalLie B := by
  constructor
  · intro h
    exact diagonal_of_cartan H
  · rintro ⟨B, rfl⟩
    exact diagonal_isCartan B

theorem cartan_basis_of_rank [H.IsCartanSubalgebra] {n : ℕ} (hd : finrank K V = n) :
    ∃ B : Basis (Fin n) K V, H = diagonalLie B := by
  subst n
  exact diagonal_of_cartan H

end BMSZ.Counting.Symmetric.Marked.Cartan
