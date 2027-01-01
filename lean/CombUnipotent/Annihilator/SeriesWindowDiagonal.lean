import CombUnipotent.Annihilator.SeriesWindowTrace
import CombUnipotent.Annihilator.SeriesWindowCross

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, IsSimpleModule R (V i)]

/-- Only one summand affects a given coordinate. -/
theorem window_diagonal
    (h : ∀ i j, i ≠ j → ∀ f : V i →ₗ[R] V j, f = 0)
    (u : Module.End R (∀ i, V i))
    (x : ∀ i, V i)
    (j : ι) :
    u x j = u (Pi.single j (x j)) j := by
  classical
  calc
    u x j = u (∑ i, Pi.single i (x i)) j := by
      rw [Finset.univ_sum_single]
    _ = (∑ i, u (Pi.single i (x i))) j := by
      rw [map_sum]
    _ = ∑ i, u (Pi.single i (x i)) j := by
      rw [Finset.sum_apply]
    _ = u (Pi.single j (x j)) j := by
      refine Finset.sum_eq_single j ?_ ?_
      · intro i _ hij
        exact window_cross h u i j hij (x i)
      · intro hj
        exact (hj (Finset.mem_univ j)).elim

end BMSZ.Counting.Continuation.AV.Packet
