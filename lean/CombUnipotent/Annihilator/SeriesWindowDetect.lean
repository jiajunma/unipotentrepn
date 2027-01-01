import CombUnipotent.Annihilator.SeriesWindowTrace
import CombUnipotent.Annihilator.SeriesWindowIsolate
import CombUnipotent.Annihilator.SeriesWindowValue

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]

/-- Each window has a separating test element. -/
theorem window_detect
    (M : ι → Fibre R)
    (hs : ∀ i, (M i).Simple)
    (hd : ∀ i j, AV.Equivalent (M i) (M j) → i = j)
    (u : ∀ i, W i →ₗ[ℂ] (M i).V)
    (p : ∀ i, (M i).V →ₗ[ℂ] W i)
    (hp : ∀ i x, p i (u i x) = x)
    (j : ι) :
    ∃ a : R, ∀ i, windowTrace (M i) (u i) (p i) a =
      if i = j then (finrank ℂ (W i) : ℂ) else 0 := by
  obtain ⟨a, ha⟩ := window_isolate M hs hd u j
  exact ⟨a, window_value M u p hp a j ha⟩

end BMSZ.Counting.Continuation.AV.Packet
