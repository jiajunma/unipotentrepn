import CombUnipotent.Analysis.OpenCellCompactChange

/-! # Full measure and quotient densities from compact transition factors -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
variable {X K G Ω F V : Type*} [TopologicalSpace K] [MeasurableSpace K]
  [CompactSpace K] [OpensMeasurableSpace K] {dk : Measure K}
  [MeasurableSpace X] [MeasurableSpace G] [MeasurableSpace Ω]
  {ν : Measure X} {μ : Measure G}
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {l : F →L[ℂ] C(K,ℂ)} {r : V →L[ℂ] C(K,ℂ)}

variable [TopologicalSpace Ω] [BorelSpace Ω] [T2Space Ω]
  {f : F → X × G → ℂ} {v : V → X × G → ℂ}

/-- Geometric change of variables and transition factors. Only the
push-forward of one positive measure is specified. -/
structure OpenOrbit (Ω : Type*) [TopologicalSpace Ω] [MeasurableSpace Ω]
    (dk : Measure K) (ν : Measure X) (μ : Measure G)
    (l : F →L[ℂ] C(K,ℂ)) (r : V →L[ℂ] C(K,ℂ))
    (f : F → X × G → ℂ) (v : V → X × G → ℂ) where
  closed : K → Ω
  cell : X × G → Ω
  weight : X × G → ℝ≥0
  left : Continuous closed
  onto : Function.Surjective closed
  right : Measurable cell
  image : IsOpen (Set.range cell)
  measurable : Measurable weight
  positive : ∀ z, 0 < weight z
  change : dk.map closed =
    ((ν.prod μ).withDensity (fun z ↦ (weight z : ℝ≥0∞))).map cell
  fibre : ∀ k k', closed k = closed k' → ∀ x y, l x k * r y k = l x k' * r y k'
  transition : ∀ k z, closed k = cell z → ∃ a b : ℂ, a*b = (weight z : ℝ) ∧
    (∀ x, f x z = a*l x k) ∧ (∀ y, v y z = b*r y k)

namespace OpenOrbit

variable (O : OpenOrbit Ω dk ν μ l r f v)
include O

theorem chart : Nonempty (DensityChart Ω dk ν μ l r f v) := by
  obtain ⟨s,hs⟩ := O.onto.hasRightInverse
  let d x y z := l x (s z) * r y (s z)
  have hq := O.left.isClosedMap.isQuotientMap O.left O.onto
  have he (x y k) : d x y (O.closed k) = l x k * r y k := O.fibre _ _ (hs _) _ _
  refine ⟨⟨O.closed,O.cell,O.weight,O.left.measurable,O.right,O.measurable,
    O.change,d,fun x y ↦ ?_,he,fun x y z ↦ ?_⟩⟩
  · apply Continuous.measurable
    rw [hq.continuous_iff]
    simp only [Function.comp_def,he]
    exact (l x).continuous.mul (r y).continuous
  · obtain ⟨a,b,hab,hf,hv⟩ := O.transition _ _ (hs (O.cell z))
    rw [NNReal.smul_def,Complex.real_smul,← hab,hf,hv]
    unfold d
    ring

omit [CompactSpace K] [T2Space Ω] in
theorem representatives :
    ∀ᵐ k ∂dk, ∃ z a b, (∀ x, l x k = a * f x z) ∧ (∀ y, r y k = b * v y z) := by
  have ho := O.image.measurableSet
  have h : ∀ᵐ w ∂dk.map O.closed, w ∈ Set.range O.cell := by
    rw [O.change]
    exact (ae_map_iff O.right.aemeasurable ho).mpr
      (Eventually.of_forall fun z ↦ Set.mem_range_self z)
  filter_upwards [(ae_map_iff O.left.measurable.aemeasurable ho).mp h] with k hk
  obtain ⟨z,hz⟩ := hk
  obtain ⟨a,b,hab,hf,hv⟩ := O.transition _ _ hz.symm
  have hn : a*b ≠ 0 := by rw [hab]; exact_mod_cast (O.positive z).ne'
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  exact ⟨z,a⁻¹,b⁻¹,fun x ↦ by rw [hf,inv_mul_cancel_left₀ ha],
    fun y ↦ by rw [hv,inv_mul_cancel_left₀ hb]⟩

end OpenOrbit
end Compact
end BMSZ.Analysis.OpenCell
