import CombUnipotent.LeviExtension.WindowSimpleEntry
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # The endomorphism entry agrees with its coordinate-supported diagonal entry -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {ι A : Type} [Fintype ι] [Ring A]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
    [∀ i, IsSimpleModule A (V i)]

/-- The endomorphism entry agrees with its coordinate-supported diagonal entry. -/
theorem window_simple_diagonal
    (h : ∀ i j, i ≠ j → ¬ Nonempty (V i ≃ₗ[A] V j))
    (u : Module.End A (∀ i, V i))
    (x : ∀ i, V i)
    (j : ι) :
    u x j = u (Pi.single j (x j)) j := by
  classical
  calc
    u x j = u (∑ k : ι, Pi.single k (x k)) j := by
      rw [Finset.univ_sum_single]
    _ = ∑ k : ι, u (Pi.single k (x k)) j := by
      rw [map_sum, Finset.sum_apply]
    _ = u (Pi.single j (x j)) j := by
      apply Finset.sum_eq_single j
      · intro k _ hk
        exact window_simple_entry h u hk (x k)
      · intro hj
        exact (hj (Finset.mem_univ j)).elim

end BMSZ.Theory.LeviExtension.CompactBase
