import CombUnipotent.Annihilator.SeriesWindowTrace
import CombUnipotent.Annihilator.SeriesWindowImage
import CombUnipotent.Annihilator.SeriesWindowDensity
import CombUnipotent.Annihilator.SeriesWindowRead

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, IsSimpleModule R (V i)]

/-- One algebra element isolates one coordinate on all chosen vectors. -/
theorem window_tuple (h : ∀ i j, i ≠ j → ∀ f : V i →ₗ[R] V j, f = 0)
    (δ : ι → Type) [∀ i, Fintype (δ i)]
    (v : ∀ i, δ i → V i)
    (j : ι) :
    ∃ a : R, ∀ i k, a • v i k = if i = j then v i k else 0 := by
  classical
  obtain ⟨a, ha⟩ := window_density h
    (Finset.univ.image (fun t : Σ i, δ i ↦
      (Pi.single t.1 (v t.1 t.2) : ∀ k, V k))) j
  refine ⟨a, fun i k ↦ ?_⟩
  apply window_read a i j (v i k)
  exact ha _ (window_image δ v i k)

end BMSZ.Counting.Continuation.AV.Packet
