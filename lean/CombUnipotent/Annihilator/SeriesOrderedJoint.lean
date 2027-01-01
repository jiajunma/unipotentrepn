import CombUnipotent.Annihilator.SeriesOrderedTests
import CombUnipotent.Annihilator.SeriesOrderedExtend
import CombUnipotent.Annihilator.SeriesOrderedRead
import CombUnipotent.Annihilator.SeriesOrderedSpan

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {ι : Type} [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]

/-- Ordered trace relations hold on every element of the pair algebra. -/
theorem ordered_joint (X : ι → HCModule S)
    (u : ∀ i, W i →ₗ[ℂ] (X i).M.V)
    (p : ∀ i, (X i).M.V →ₗ[ℂ] W i)
    (d : ι → ℂ)
    (h : (∑ i, d i • orderedTrace X u p i) = 0) :
    (∑ i, d i • windowTrace (X i).joint (u i) (p i)) = 0 := by
  funext a
  simpa [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, ordered_read] using
    ordered_extend X u p d h (jointTuple X a) (ordered_span X a)

end BMSZ.Counting.Continuation.AV.Packet
