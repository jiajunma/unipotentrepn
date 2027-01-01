import CombUnipotent.Annihilator.SeriesOrderedTests

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {ι : Type} [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]

/-- Evaluate a relation on ordered trace functions at one pair. -/
theorem ordered_relation
    (X : ι → HCModule S)
    (u : ∀ i, W i →ₗ[ℂ] (X i).M.V)
    (p : ∀ i, (X i).M.V →ₗ[ℂ] W i)
    (d : ι → ℂ)
    (h : (∑ i, d i • orderedTrace X u p i) = 0)
    (t : D.U × S.K.G) :
    (∑ i, d i * tupleTrace X u p i (orderedTuple X t)) = 0 := by
  have ht := congrFun h t
  simpa [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, orderedTrace] using ht

end BMSZ.Counting.Continuation.AV.Packet
