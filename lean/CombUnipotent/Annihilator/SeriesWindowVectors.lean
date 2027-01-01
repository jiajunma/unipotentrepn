import CombUnipotent.Annihilator.SeriesWindowTrace
import CombUnipotent.Annihilator.SeriesWindowTuple
import CombUnipotent.Annihilator.SeriesWindowVanish
import CombUnipotent.Annihilator.SeriesWindowSimple

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]

/-- Simultaneous isolation in the original operator notation. -/
theorem window_vectors (M : ι → Fibre R)
    (hs : ∀ i, (M i).Simple)
    (hd : ∀ i j, AV.Equivalent (M i) (M j) → i = j)
    (δ : ι → Type) [∀ i, Fintype (δ i)]
    (v : ∀ i, δ i → (M i).V)
    (j : ι) :
    ∃ a : R, ∀ i k, (M i).d a (v i k) = if i = j then v i k else 0 := by
  letI : ∀ i, Module R (M i).V := fun i ↦ windowAction (M i)
  letI : ∀ i, IsSimpleModule R (M i).V := fun i ↦ window_simple (M i) (hs i)
  obtain ⟨a, ha⟩ := window_tuple (R := R) (V := fun i ↦ (M i).V)
    (window_vanish M hs hd) δ v j
  exact ⟨a, fun i k ↦ ha i k⟩

end BMSZ.Counting.Continuation.AV.Packet
