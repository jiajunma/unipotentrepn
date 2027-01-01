import CombUnipotent.Annihilator.SeriesWindowTrace
import CombUnipotent.Annihilator.SeriesWindowEquivalent

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]

/-- Distinct simple fibres have zero cross maps. -/
theorem window_vanish
    (M : ι → Fibre R)
    (hs : ∀ i, (M i).Simple)
    (hd : ∀ i j, AV.Equivalent (M i) (M j) → i = j) :
    letI : ∀ i, Module R (M i).V := fun i ↦ windowAction (M i)
    ∀ i j, i ≠ j → ∀ f : (M i).V →ₗ[R] (M j).V, f = 0 := by
  letI : ∀ i, Module R (M i).V := fun i ↦ windowAction (M i)
  intro i j hij f
  by_contra hf
  exact hij (hd i j (window_equivalent (M i) (M j) (hs i) (hs j) f hf))

end BMSZ.Counting.Continuation.AV.Packet
