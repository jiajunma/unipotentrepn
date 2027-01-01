import CombUnipotent.Annihilator.SeriesOrderedTests
import CombUnipotent.Annihilator.SeriesOrderedJoint

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {ι : Type} [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]

/-- Independence of compressed traces only needs ordered test operators. -/
theorem ordered_independent
    (X : ι → HCModule S)
    (u : ∀ i, W i →ₗ[ℂ] (X i).M.V)
    (p : ∀ i, (X i).M.V →ₗ[ℂ] W i)
    (hi : LinearIndependent ℂ (fun i ↦ windowTrace (X i).joint (u i) (p i))) :
    LinearIndependent ℂ (orderedTrace X u p) := by
  apply Fintype.linearIndependent_iff.mpr
  intro d h
  exact (Fintype.linearIndependent_iff.mp hi) d (ordered_joint X u p d h)

end BMSZ.Counting.Continuation.AV.Packet
