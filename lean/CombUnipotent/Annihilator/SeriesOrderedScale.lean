import CombUnipotent.Annihilator.SeriesOrderedTests

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {ι : Type} [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]

/-- The compressed coordinate trace respects scalars. -/
theorem ordered_scale
    (X : ι → HCModule S)
    (u : ∀ i, W i →ₗ[ℂ] (X i).M.V)
    (p : ∀ i, (X i).M.V →ₗ[ℂ] W i)
    (i : ι)
    (r : ℂ)
    (b : ∀ i, Module.End ℂ (X i).M.V) :
    tupleTrace X u p i (r • b) = r * tupleTrace X u p i b := by
  unfold tupleTrace
  rw [Pi.smul_apply]
  have h : (p i).comp ((r • b i).comp (u i)) =
      r • (p i).comp ((b i).comp (u i)) := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
  rw [h, map_smul, smul_eq_mul]

end BMSZ.Counting.Continuation.AV.Packet
