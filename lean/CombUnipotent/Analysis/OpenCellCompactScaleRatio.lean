import CombUnipotent.Analysis.OpenCellCompactScaleShift

/-! # The modular character is the ratio of the two coordinate scalars -/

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
variable [TopologicalSpace P] [IsTopologicalGroup P] [LocallyCompactSpace P]
  [BorelSpace P] [SecondCountableTopology P] [T2Space P]
  (dp : Measure P) [dp.IsHaarMeasure]
namespace Chart
variable (A : Chart μ c d) [SFinite μ] {g f : X → ℝ≥0∞} (hg : Measurable g)
  (hf : Measurable f)

include hg hf in
theorem compare_shift (p : P) :
    (A.total dp f * ∫⁻ x, g (A.right p x) ∂μ) =
      ((c p : ℝ≥0∞) * (modularCharacter p : ℝ≥0∞)) *
        (A.total dp f * ∫⁻ x, g x ∂μ) := by
  rw [A.compare dp hf (show Measurable (fun x ↦ g (A.right p x)) from hg.comp (A.mr _)),
    A.compare dp hf hg]
  have h₀ : Measurable (A.weight dp g) := by
    apply Measurable.lintegral_prod_right' (ν := dp)
      (f := fun z : X × P ↦ (c z.2⁻¹ : ℝ≥0∞) * g (A.left z.2 z.1))
    exact ((A.mc.comp measurable_snd.inv).coe_nnreal_ennreal.mul
      (hg.comp (A.joint.comp (measurable_snd.prodMk measurable_fst))))
  rw [← lintegral_const_mul _ (show Measurable (fun x ↦ f x * A.weight dp g x) from hf.mul h₀)]
  apply lintegral_congr_ae
  filter_upwards [A.full]
  rintro _ ⟨u,rfl⟩
  rw [mul_left_comm]
  exact congrArg (fun a ↦ f (A.q u)*a) (A.weight_right dp hg p u)

include hg hf in
theorem ratio (h₁ : A.total dp f ≠ 0) (h₂ : A.total dp f ≠ ⊤)
    (h₃ : (∫⁻ x, g x ∂μ) ≠ 0) (h₄ : (∫⁻ x, g x ∂μ) ≠ ⊤) (p : P) :
    d p = (c p : ℝ≥0∞) * (modularCharacter p : ℝ≥0∞) := by
  have he := A.compare_shift dp hg hf p
  rw [A.right_scale p _ hg,mul_left_comm] at he
  exact (ENNReal.mul_left_inj (mul_ne_zero h₁ h₃) (ENNReal.mul_ne_top h₂ h₄)).mp he

end Chart
end ParabolicScale
end Compact
end BMSZ.Analysis.OpenCell
