import CombUnipotent.Theory.JAMSRootSupport
import CombUnipotent.Theory.JAMSMatrixFlag

/-! # Finiteness and recognition of the positive weights of the matrix flag -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped ComplexOrder
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open Module
open BMSZ.Counting.Continuation.AV

theorem matrix_root_finite (f : Family) (n : ℕ) :
    Set.Finite {α | (matrixFlag f n).Positive α} := by
  apply (Set.finite_range (fun p : Fin n × Fin n ↦ entryWeight f p.1 p.2)).subset
  intro α hα
  rcases hα with ⟨ha, x, hb, hx, he⟩
  obtain ⟨i, j, hn⟩ := matrix_nonzero_entry (x := x) hx
  exact ⟨(i, j), (weight_of_entry (x := x) (α := α) he hn).symm⟩

theorem positive_matrix_iff {f : Family} {n : ℕ} (α : Module.Dual ℂ (matrixDiagonal f n)) :
    (matrixFlag f n).Positive α ↔ α ≠ 0 ∧ ∃ x : f.Lie n, x ∈ matrixUpper f n ∧ x ≠ 0 ∧ ∀ i j,
      x.val i j ≠ 0 → α = entryWeight f i j := by
  constructor
  · rintro ⟨ha, x, hb, hx, he⟩
    exact ⟨ha, x, hb, hx,
      fun i j hij ↦ weight_of_entry (f := f) (n := n) (α := α) (x := x) he hij⟩
  · rintro ⟨ha, x, hb, hx, h⟩
    exact ⟨ha, x, hb, hx,
      root_of_support (f := f) (n := n) (α := α) (x := x) h⟩

end BMSZ.Theory.Paper.JAMS.Family
