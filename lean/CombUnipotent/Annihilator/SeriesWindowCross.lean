import CombUnipotent.Annihilator.SeriesWindowTrace

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, IsSimpleModule R (V i)]

/-- An off-diagonal component vanishes. -/
theorem window_cross
    (h : ∀ i j, i ≠ j → ∀ f : V i →ₗ[R] V j, f = 0)
    (u : Module.End R (∀ i, V i))
    (i j : ι) (hne : i ≠ j)
    (y : V i) :
    u (Pi.single i y) j = 0 := by
  have hzero := h i j hne ((LinearMap.proj j).comp (u.comp (LinearMap.single R V i)))
  exact DFunLike.congr_fun hzero y

end BMSZ.Counting.Continuation.AV.Packet
