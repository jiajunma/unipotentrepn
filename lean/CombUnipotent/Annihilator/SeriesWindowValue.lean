import CombUnipotent.Annihilator.SeriesWindowTrace
import CombUnipotent.Annihilator.SeriesWindowIdentity
import CombUnipotent.Annihilator.SeriesWindowZero

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]

/-- A compressed projection reads one dimension. -/
theorem window_value (M : ι → Fibre R)
    (u : ∀ i, W i →ₗ[ℂ] (M i).V)
    (p : ∀ i, (M i).V →ₗ[ℂ] W i)
    (hp : ∀ i x, p i (u i x) = x)
    (a : R) (j : ι)
    (h : ∀ i x, (M i).d a (u i x) = if i = j then u i x else 0) :
    ∀ i, windowTrace (M i) (u i) (p i) a =
      if i = j then (finrank ℂ (W i) : ℂ) else 0 := by
  intro i
  by_cases hij : i = j
  · rw [if_pos hij]
    apply window_identity M u p hp a i
    intro x
    simpa [hij] using h i x
  · rw [if_neg hij]
    apply window_zero M u p a i
    intro x
    simpa [hij] using h i x

end BMSZ.Counting.Continuation.AV.Packet
