import CombUnipotent.Annihilator.SeriesOrderedTests

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {ι : Type} [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]

/-- The compressed coordinate trace is additive. -/
theorem ordered_plus
    (X : ι → HCModule S)
    (u : ∀ i, W i →ₗ[ℂ] (X i).M.V)
    (p : ∀ i, (X i).M.V →ₗ[ℂ] W i)
    (i : ι)
    (b c : ∀ i, Module.End ℂ (X i).M.V) :
    tupleTrace X u p i (b + c) = tupleTrace X u p i b + tupleTrace X u p i c := by
  simp only [tupleTrace, Pi.add_apply, LinearMap.add_comp, LinearMap.comp_add, map_add]

end BMSZ.Counting.Continuation.AV.Packet
