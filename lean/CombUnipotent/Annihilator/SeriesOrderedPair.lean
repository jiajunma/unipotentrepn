import CombUnipotent.Annihilator.SeriesOrderedTests
import CombUnipotent.Annihilator.SeriesOrderedIndependent
import CombUnipotent.Annihilator.SeriesWindowPair

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {ι : Type} [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]

/-- The residual traces of ordered words distinguish all simple pairs. -/
theorem ordered_pair (X : ι → HCModule S)
    (hs : ∀ i, (X i).Simple)
    (hd : ∀ i j, (X i).Equivalent (X j) → i = j)
    (u : ∀ i, W i →ₗ[ℂ] (X i).M.V)
    (p : ∀ i, (X i).M.V →ₗ[ℂ] W i)
    (hp : ∀ i x, p i (u i x) = x)
    (hn : ∀ i, Nontrivial (W i)) :
    LinearIndependent ℂ (orderedTrace X u p) := by
  exact ordered_independent X u p (window_pair X hs hd u p hp hn)

end BMSZ.Counting.Continuation.AV.Packet
