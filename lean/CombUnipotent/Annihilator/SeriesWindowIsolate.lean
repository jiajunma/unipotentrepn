import CombUnipotent.Annihilator.SeriesWindowTrace
import CombUnipotent.Annihilator.SeriesWindowFix
import CombUnipotent.Annihilator.SeriesWindowKill
import CombUnipotent.Annihilator.SeriesWindowVectors

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]

/-- One algebra element acts as a specified projection on all finite windows. -/
theorem window_isolate (M : ι → Fibre R)
    (hs : ∀ i, (M i).Simple)
    (hd : ∀ i j, AV.Equivalent (M i) (M j) → i = j)
    (u : ∀ i, W i →ₗ[ℂ] (M i).V)
    (j : ι) :
    ∃ a : R, ∀ i x, (M i).d a (u i x) = if i = j then u i x else 0 := by
  obtain ⟨a, ha⟩ := window_vectors M hs hd (fun i => Fin (finrank ℂ (W i)))
    (fun i k => u i (finBasis ℂ (W i) k)) j
  refine ⟨a, fun i x => ?_⟩
  by_cases hij : i = j
  · rw [if_pos hij]
    apply window_fix (M i) (u i) a
    intro k
    have hk := ha i k
    rw [if_pos hij] at hk
    exact hk
  · rw [if_neg hij]
    apply window_kill (M i) (u i) a
    intro k
    have hk := ha i k
    rw [if_neg hij] at hk
    exact hk

end BMSZ.Counting.Continuation.AV.Packet
