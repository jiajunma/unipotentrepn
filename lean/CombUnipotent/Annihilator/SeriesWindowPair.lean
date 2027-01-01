import CombUnipotent.Annihilator.SeriesWindowTrace
import CombUnipotent.Annihilator.SeriesWindowJoint
import CombUnipotent.Annihilator.SeriesWindowDistinct
import CombUnipotent.Annihilator.SeriesWindowIndependent

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}

/-- Independence of finite window traces for inequivalent simple pairs. -/
theorem window_pair (X : ι → HCModule S)
    (hs : ∀ i, (X i).Simple)
    (hd : ∀ i j, (X i).Equivalent (X j) → i = j)
    (u : ∀ i, W i →ₗ[ℂ] (X i).M.V)
    (p : ∀ i, (X i).M.V →ₗ[ℂ] W i)
    (hp : ∀ i x, p i (u i x) = x)
    (hn : ∀ i, Nontrivial (W i)) :
    LinearIndependent ℂ (fun i ↦ windowTrace (X i).joint (u i) (p i)) := by
  exact window_independent (fun i ↦ (X i).joint) (window_joint X hs)
    (window_distinct X hd) u p hp hn

end BMSZ.Counting.Continuation.AV.Packet
