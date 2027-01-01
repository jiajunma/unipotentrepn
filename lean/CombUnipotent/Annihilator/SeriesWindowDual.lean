import CombUnipotent.Annihilator.SeriesWindowTrace
import CombUnipotent.Annihilator.SeriesWindowDetect
import CombUnipotent.Annihilator.SeriesWindowPositive

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]

/-- Evaluation at a separating element supplies a normalized dual coordinate. -/
theorem window_dual
    (M : ι → Fibre R)
    (hs : ∀ i, (M i).Simple)
    (hd : ∀ i j, AV.Equivalent (M i) (M j) → i = j)
    (u : ∀ i, W i →ₗ[ℂ] (M i).V)
    (p : ∀ i, (M i).V →ₗ[ℂ] W i)
    (hp : ∀ i x, p i (u i x) = x)
    (hn : ∀ i, Nontrivial (W i))
    (j : ι) :
    ∃ g : (R → ℂ) →ₗ[ℂ] ℂ,
      g (windowTrace (M j) (u j) (p j)) = 1 ∧
        ∀ i, i ≠ j → g (windowTrace (M i) (u i) (p i)) = 0 := by
  obtain ⟨a, ha⟩ := window_detect M hs hd u p hp j
  refine ⟨(finrank ℂ (W j) : ℂ)⁻¹ • (LinearMap.proj a : (R → ℂ) →ₗ[ℂ] ℂ), ?_, ?_⟩
  · change (finrank ℂ (W j) : ℂ)⁻¹ * windowTrace (M j) (u j) (p j) a = 1
    rw [ha j, if_pos rfl]
    exact inv_mul_cancel₀ (window_positive hn j)
  · intro i hi
    change (finrank ℂ (W j) : ℂ)⁻¹ * windowTrace (M i) (u i) (p i) a = 0
    rw [ha i, if_neg hi, mul_zero]

end BMSZ.Counting.Continuation.AV.Packet
