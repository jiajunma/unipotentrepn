import CombUnipotent.Analysis.OpenCellCompactPolarImage
import Mathlib.MeasureTheory.Group.ModularCharacter

/-! # An orbit chart with left and right integration scalars -/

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

/-- One full-measure orbit, possibly parametrized by a covering group.
The reference measure in the coordinates need not be Haar. -/
structure Chart (μ : Measure X) (c : P →* ℝ≥0) (d : P → ℝ≥0∞) where
  q : P → X
  left : P → X → X
  right : P → X → X
  sample : Measurable q
  joint : Measurable (Function.uncurry left)
  mc : Measurable c
  mr : ∀ p, Measurable (right p)
  full : ∀ᵐ x ∂μ, x ∈ Set.range q
  left_eq : ∀ p u, left p (q u) = q (p*u)
  right_eq : ∀ p u, right p (q u) = q (u*p)
  left_scale : ∀ p, ∀ f : X → ℝ≥0∞, Measurable f →
    (∫⁻ x, f (left p x) ∂μ) = (c p : ℝ≥0∞) * ∫⁻ x, f x ∂μ
  right_scale : ∀ p, ∀ f : X → ℝ≥0∞, Measurable f →
    (∫⁻ x, f (right p x) ∂μ) = d p * ∫⁻ x, f x ∂μ

namespace Chart
variable (A : Chart μ c d)

theorem ml (p) : Measurable (A.left p) := A.joint.comp (measurable_const.prodMk measurable_id)

theorem ml' (x) : Measurable fun p ↦ A.left p x :=
  A.joint.comp (measurable_id.prodMk measurable_const)

variable (dp : Measure P) [MeasurableMul P] [MeasurableInv P] [dp.IsMulLeftInvariant]
  {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)

def total (f : X → ℝ≥0∞) := ∫⁻ p, f (A.q p⁻¹) ∂dp

include hf in
theorem total_eq (u : P) :
    (∫⁻ p, f (A.left p⁻¹ (A.q u)) ∂dp) = A.total dp f := by
  have hs := (measurePreserving_mul_left dp u).lintegral_comp
    (show Measurable (fun p ↦ f (A.left p⁻¹ (A.q u))) from
      hf.comp ((A.ml' _).comp measurable_inv))
  rw [← hs]
  simp only [A.left_eq,mul_inv_rev,inv_mul_cancel_right,total]

end Chart
end ParabolicScale
end Compact
end BMSZ.Analysis.OpenCell
