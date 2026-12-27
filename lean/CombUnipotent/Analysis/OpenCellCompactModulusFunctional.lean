import CombUnipotent.Analysis.OpenCellCompactModulusSection

/-! # Right invariant integrals over a conull orbit -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
namespace Modulus
variable {S H K : Type*} [Group S] [Group H] [MeasurableSpace S] [MeasurableSpace H]
  [MeasurableSpace K] [MeasurableInv S] [MeasurableMul₂ H]
  {η : S →* H} {d : H → ℝ≥0∞} {r : K → H} {f : H → ℝ≥0∞}
  {dk : Measure K} {ds : Measure S}

def sample (η : S →* H) (r : K → H) (z : K × S) := η z.2⁻¹ * r z.1

def lift (d : H → ℝ≥0∞) (f : H → ℝ≥0∞) (x : H) := (d x)⁻¹ * f x

def weighted (dk : Measure K) (ds : Measure S) (η : S →* H)
    (r : K → H) (d : H → ℝ≥0∞) (f : H → ℝ≥0∞) :=
  ∫⁻ k, ∫⁻ s, lift d f (η s⁻¹ * r k) ∂ds ∂dk

theorem sample_meas (hη : Measurable η) (hr : Measurable r) :
    Measurable (sample η r) := (hη.comp measurable_snd.inv).mul (hr.comp measurable_fst)

omit [MeasurableMul₂ H] [Group H] in
theorem lift_meas (hd : Measurable d) (hf : Measurable f) : Measurable (lift d f) :=
  hd.inv.mul hf

theorem product (dk : Measure K) (ds : Measure S) [SFinite ds]
    (hη : Measurable η) (hr : Measurable r) (hd : Measurable d) (hf : Measurable f) :
    weighted dk ds η r d f =
      ∫⁻ z, (d (sample η r z))⁻¹ * f (sample η r z) ∂dk.prod ds :=
  (lintegral_prod _ (((lift_meas hd hf).comp (sample_meas hη hr)).aemeasurable)).symm

variable {Ω : Type*} [MeasurableSpace Ω] {q : H → Ω} {σ : Ω → H} {u : K → Ω}

structure Chart (dk : Measure K) (u : K → Ω) (q : H → Ω) (η : S →* H)
    (d : H → ℝ≥0∞) : Prop where
  full : ∀ᵐ k ∂dk, u k ∈ Set.range q
  equal : ∀ x y, q x = q y ↔ ∃ s, x = η s * y
  positive : ∀ h, d h ≠ 0
  finite : ∀ h, d h ≠ ⊤
  covariant : ∀ s h, d (η s*h) = d (η s) * d h
  jacobian : ∀ (r : K → H), Measurable r → (∀ᵐ k ∂dk, q (r k) = u k) →
    ∀ (g : H) (h : Ω → ℝ≥0∞), Measurable h →
      (∫⁻ k, d (r k*g) * (d (r k))⁻¹ * h (q (r k*g)) ∂dk) = ∫⁻ k, h (u k) ∂dk

end Modulus
end Compact
end BMSZ.Analysis.OpenCell
