import CombUnipotent.Annihilator.SeriesOrderedTests
import CombUnipotent.Annihilator.SeriesOrderedPlus
import CombUnipotent.Annihilator.SeriesOrderedScale
import CombUnipotent.Annihilator.SeriesOrderedZero
import CombUnipotent.Annihilator.SeriesOrderedRelation

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {ι : Type} [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]

/-- The same trace relation holds on the whole ordered span. -/
theorem ordered_extend (X : ι → HCModule S)
    (u : ∀ i, W i →ₗ[ℂ] (X i).M.V)
    (p : ∀ i, (X i).M.V →ₗ[ℂ] W i)
    (d : ι → ℂ)
    (h : (∑ i, d i • orderedTrace X u p i) = 0)
    (b : ∀ i, Module.End ℂ (X i).M.V)
    (hb : b ∈ orderedSpan X) :
    (∑ i, d i * tupleTrace X u p i b) = 0 := by
  unfold orderedSpan at hb
  induction hb using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      exact ordered_relation X u p d h t
  | zero =>
      simp [ordered_zero]
  | add x y hx hy ihx ihy =>
      simp_rw [ordered_plus, mul_add]
      rw [Finset.sum_add_distrib, ihx, ihy, add_zero]
  | smul r x hx ihx =>
      calc
        (∑ i, d i * tupleTrace X u p i (r • x)) =
            ∑ i, r * (d i * tupleTrace X u p i x) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [ordered_scale, mul_left_comm]
        _ = r * (∑ i, d i * tupleTrace X u p i x) := by
              rw [Finset.mul_sum]
        _ = 0 := by rw [ihx, mul_zero]

end BMSZ.Counting.Continuation.AV.Packet
