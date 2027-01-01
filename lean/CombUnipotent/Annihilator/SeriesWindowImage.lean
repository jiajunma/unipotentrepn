import CombUnipotent.Annihilator.SeriesWindowTrace

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, IsSimpleModule R (V i)]

/-- All the window vectors occur in one finite test set. -/
theorem window_image (δ : ι → Type) [∀ i, Fintype (δ i)]
    (v : ∀ i, δ i → V i) (i : ι) (k : δ i) :
    (Pi.single i (v i k) : ∀ t, V t) ∈
      Finset.univ.image (fun t : Σ i, δ i ↦
        (Pi.single t.1 (v t.1 t.2) : ∀ k, V k)) := by
  exact Finset.mem_image.mpr ⟨⟨i, k⟩, Finset.mem_univ _, rfl⟩

end BMSZ.Counting.Continuation.AV.Packet
