import CombUnipotent.LeviExtension.WindowSimpleDiagonal
import CombUnipotent.LeviExtension.WindowSimpleEntry
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Pairwise Schur orthogonality makes u commute with coordinate projections -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {ι A : Type} [Fintype ι] [Ring A]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
    [∀ i, IsSimpleModule A (V i)]

/-- Pairwise Schur orthogonality makes u commute with coordinate projections. -/
theorem window_simple_commutes (h : ∀ i j, i ≠ j → ¬ Nonempty (V i ≃ₗ[A] V j))
    (u : Module.End A (∀ i, V i)) (x : ∀ i, V i) (j : ι) :
    Pi.single j (u x j) = u (Pi.single j (x j)) := by
  classical
  funext i
  by_cases hij : i = j
  · subst i
    simpa only [Pi.single_eq_same] using window_simple_diagonal h u x j
  · have hji : j ≠ i := Ne.symm hij
    have hoff : u (Pi.single j (x j)) i = 0 :=
      window_simple_entry h u hji (x j)
    rw [Pi.single_eq_of_ne hij]
    exact hoff.symm

end BMSZ.Theory.LeviExtension.CompactBase
