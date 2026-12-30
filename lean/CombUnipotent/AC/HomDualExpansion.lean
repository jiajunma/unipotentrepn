import CombUnipotent.AC.HomPoints

/-! # Expansion by trace coordinates -/

namespace BMSZ.AC.TypeA.HomSymbol
open BMSZ
open BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol
open BMSZ.Howe.JointTest
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.Fock
open MvPolynomial Module
open scoped Classical
set_option maxHeartbeats 650000
open BMSZ.Theory.Paper.JAMS.Quadratic

/-- The trace coordinates span the whole dual of the endomorphism space. -/
theorem coordinate_expansion {n : ℕ} (u : Coordinate (AxisSpace n)) (F : Module.End ℂ (AxisSpace n)) :
  u F = ∑ i : Fin n, ∑ j : Fin n,
        u (Matrix.toLin' (Matrix.single j i (1 : ℂ))) * readEntry i j F := by
  obtain ⟨A, rfl⟩ := (Matrix.toLin').surjective F
  have hread : ∀ i j : Fin n, readEntry i j (Matrix.toLin' A) = A j i := by
    intro i j
    show (Matrix.toLin' A) (Pi.single i (1 : ℂ)) j = A j i
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
  have h := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ ↦ u (Matrix.toLin' B)) (matrix_unit_expansion A)
  simp only [map_sum, map_smul] at h
  rw [← h]
  simp only [hread, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end BMSZ.AC.TypeA.HomSymbol
