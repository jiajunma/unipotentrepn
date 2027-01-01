import CombUnipotent.Annihilator.SeriesWindowTrace

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]

/-- Compression of the identity on a window. -/
theorem window_identity (M : ι → Fibre R)
    (u : ∀ i, W i →ₗ[ℂ] (M i).V)
    (p : ∀ i, (M i).V →ₗ[ℂ] W i)
    (hp : ∀ i x, p i (u i x) = x)
    (a : R)
    (i : ι)
    (h : ∀ x, (M i).d a (u i x) = u i x) :
    windowTrace (M i) (u i) (p i) a = (finrank ℂ (W i) : ℂ) := by
  have hcomp : (p i).comp (((M i).d a).comp (u i)) = LinearMap.id := by
    ext x
    change p i ((M i).d a (u i x)) = x
    rw [h x, hp i x]
  unfold windowTrace
  rw [hcomp, LinearMap.trace_id]

end BMSZ.Counting.Continuation.AV.Packet
