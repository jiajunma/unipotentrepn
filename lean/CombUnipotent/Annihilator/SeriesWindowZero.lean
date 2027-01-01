import CombUnipotent.Annihilator.SeriesWindowTrace

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]

/-- Compression of zero on a window. -/
theorem window_zero (M : ι → Fibre R) (u : ∀ i, W i →ₗ[ℂ] (M i).V) (p : ∀ i, (M i).V →ₗ[ℂ] W i) (a : R) (i : ι) (h : ∀ x, (M i).d a (u i x) = 0) : windowTrace (M i) (u i) (p i) a = 0 := by
  unfold windowTrace
  have hzero : (p i).comp (((M i).d a).comp (u i)) = 0 := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [h x, map_zero]
  rw [hzero]
  exact map_zero _

end BMSZ.Counting.Continuation.AV.Packet
