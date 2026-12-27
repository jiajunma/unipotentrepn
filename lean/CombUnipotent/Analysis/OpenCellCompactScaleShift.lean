import CombUnipotent.Analysis.OpenCellCompactScaleFubini

/-! # Right translation in weighted coordinates -/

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

theorem right_shift (p : P) {f : P → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f (x*p) ∂dp) = (modularCharacter p : ℝ≥0∞) * ∫⁻ x, f x ∂dp := by
  have h : dp.map (fun x ↦ x*p) = (modularCharacter p : ℝ≥0∞) • dp := by
    change _ = modularCharacterFun p • dp
    rw [map_right_mul_eq_modularCharacterFun_smul]
  rw [← lintegral_map hf (show Measurable (fun x : P ↦ x*p) from measurable_id.mul_const p),h,lintegral_smul_measure]
  rfl

omit [TopologicalSpace P] [IsTopologicalGroup P] [LocallyCompactSpace P] [MeasurableSpace P]
    [BorelSpace P] [SecondCountableTopology P] [T2Space P] in
theorem conjugate (c : P →* ℝ≥0) (u p) : c (u*p*u⁻¹) = c p := by
  rw [map_mul,map_mul,mul_comm (c u),mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

namespace Chart
variable (A : Chart μ c d) {g : X → ℝ≥0∞} (hg : Measurable g)

include hg in
theorem weight_right (p u : P) :
    A.weight dp (g ∘ A.right p) (A.q u) =
      ((c p : ℝ≥0∞) * (modularCharacter p : ℝ≥0∞)) * A.weight dp g (A.q u) := by
  let a := u*p*u⁻¹
  let F (x : P) := (c x⁻¹ : ℝ≥0∞) * g (A.left x (A.q u))
  have hF : Measurable F := (A.mc.comp measurable_inv).coe_nnreal_ennreal.mul (hg.comp (A.ml' _))
  have he (x : P) : c x⁻¹ = c p * c (x*a)⁻¹ := by
    rw [← show c a = c p from conjugate c u p,← map_mul,mul_inv_rev,mul_inv_cancel_left]
  calc
    _ = ∫⁻ x, (c p : ℝ≥0∞) * F (x*a) ∂dp := by
      apply lintegral_congr
      intro x
      simp only [F,Function.comp_apply,A.left_eq,A.right_eq,he x,ENNReal.coe_mul,mul_assoc,a,
        inv_mul_cancel,mul_one]
    _ = _ := by
      rw [lintegral_const_mul _ (show Measurable (fun x ↦ F (x*a)) from
        hF.comp (measurable_id.mul_const _)),right_shift dp a hF,
        show modularCharacter a = modularCharacter p from conjugate modularCharacter u p,mul_assoc]
      rfl

end Chart
end ParabolicScale
end Compact
end BMSZ.Analysis.OpenCell
