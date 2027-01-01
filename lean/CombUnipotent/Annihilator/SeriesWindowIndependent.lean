import CombUnipotent.Annihilator.SeriesWindowTrace
import CombUnipotent.Annihilator.SeriesWindowDual
import CombUnipotent.Annihilator.SeriesProbeDual

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]

/-- Residual traces are independent on a finite family of separated simple modules. -/
theorem window_independent (M : ι → Fibre R)
    (hs : ∀ i, (M i).Simple)
    (hd : ∀ i j, AV.Equivalent (M i) (M j) → i = j)
    (u : ∀ i, W i →ₗ[ℂ] (M i).V)
    (p : ∀ i, (M i).V →ₗ[ℂ] W i)
    (hp : ∀ i x, p i (u i x) = x)
    (hn : ∀ i, Nontrivial (W i)) :
    LinearIndependent ℂ (fun i ↦ windowTrace (M i) (u i) (p i)) := by
  refine probe_dual _ ?_
  intro i
  obtain ⟨g, hg, hg'⟩ := window_dual M hs hd u p hp hn i
  refine ⟨g, ?_, hg'⟩
  rw [hg]
  exact one_ne_zero

end BMSZ.Counting.Continuation.AV.Packet
