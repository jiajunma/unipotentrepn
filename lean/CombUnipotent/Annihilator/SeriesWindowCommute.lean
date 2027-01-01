import CombUnipotent.Annihilator.SeriesWindowTrace
import CombUnipotent.Annihilator.SeriesWindowCross
import CombUnipotent.Annihilator.SeriesWindowDiagonal

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, IsSimpleModule R (V i)]

/-- The coordinate projection commutes with the endomorphism algebra. -/
theorem window_commute
    (h : ∀ i j, i ≠ j → ∀ f : V i →ₗ[R] V j, f = 0)
    (u : Module.End R (∀ i, V i))
    (x : ∀ i, V i)
    (j : ι) :
    (Pi.single j (u x j) : ∀ i, V i) = u (Pi.single j (x j)) := by
  classical
  funext i
  by_cases hij : i = j
  · subst i
    simpa using window_diagonal h u x j
  · have hji : j ≠ i := Ne.symm hij
    have hr := window_cross h u j i hji (x j)
    simp [hij, hji, hr]

end BMSZ.Counting.Continuation.AV.Packet
