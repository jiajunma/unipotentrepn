import CombUnipotent.Analysis.OpenCellCompactScaleChart

/-! # Fubini comparison of the orbit measure and Haar measure -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
namespace ParabolicScale
open MeasureTheory.Measure
variable {P X : Type*} [Group P] [MeasurableSpace P] [MeasurableSpace X]
  {μ : Measure X} {c : P →* ℝ≥0} {d : P → ℝ≥0∞}
namespace Chart
variable (A : Chart μ c d) (dp : Measure P) [MeasurableMul P] [MeasurableInv P]
  [dp.IsMulLeftInvariant] {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)

def weight (g : X → ℝ≥0∞) (x : X) :=
  ∫⁻ p, (c p⁻¹ : ℝ≥0∞) * g (A.left p x) ∂dp

include hf hg in
omit [MeasurableMul P] [MeasurableInv P] in
theorem left_change (p : P) :
    (∫⁻ x, f (A.left p⁻¹ x) * g x ∂μ) =
      ∫⁻ x, f x * ((c p⁻¹ : ℝ≥0∞) * g (A.left p x)) ∂μ := by
  have h : Measurable (fun x ↦ f x * g (A.left p x)) := hf.mul (hg.comp (A.ml p))
  calc
    _ = ∫⁻ x, f (A.left p⁻¹ x) * g (A.left p (A.left p⁻¹ x)) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [A.full]
      rintro _ ⟨u,rfl⟩
      rw [A.left_eq,A.left_eq,mul_inv_cancel_left]
    _ = _ := by
      rw [A.left_scale p⁻¹ _ h,← lintegral_const_mul _ h]
      exact lintegral_congr fun x ↦ mul_left_comm _ _ _

include hf hg in
theorem compare [SFinite μ] [SFinite dp] :
    A.total dp f * (∫⁻ x, g x ∂μ) = ∫⁻ x, f x * A.weight dp g x ∂μ := by
  have hf' : Measurable (fun z : X × P ↦ f (A.left z.2⁻¹ z.1) * g z.1) :=
    (hf.comp (A.joint.comp (measurable_snd.inv.prodMk measurable_fst))).mul
      (hg.comp measurable_fst)
  have hg' : Measurable (fun z : P × X ↦ f z.2 * ((c z.1⁻¹ : ℝ≥0∞) * g (A.left z.1 z.2))) :=
    (hf.comp measurable_snd).mul
      ((A.mc.comp measurable_fst.inv).coe_nnreal_ennreal.mul (hg.comp A.joint))
  rw [← lintegral_const_mul _ hg]
  calc
    _ = ∫⁻ x, ∫⁻ p, f (A.left p⁻¹ x) * g x ∂dp ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [A.full]
      rintro _ ⟨u,rfl⟩
      rw [lintegral_mul_const (f := fun p ↦ f (A.left p⁻¹ (A.q u))) _ (hf.comp ((A.ml' _).comp measurable_inv)),A.total_eq dp hf]
    _ = _ := by
      rw [lintegral_lintegral_swap hf'.aemeasurable]
      simp_rw [A.left_change hf hg]
      rw [lintegral_lintegral_swap hg'.aemeasurable]
      exact lintegral_congr fun x ↦ lintegral_const_mul _
        ((A.mc.comp measurable_inv).coe_nnreal_ennreal.mul (hg.comp (A.ml' x)))

end Chart
end ParabolicScale
end Compact
end BMSZ.Analysis.OpenCell
