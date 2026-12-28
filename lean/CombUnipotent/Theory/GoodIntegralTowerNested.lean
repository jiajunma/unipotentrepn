import CombUnipotent.Theory.GoodIntegralTowerWeight

/-! # Fubini for a positive integrand with a prescribed outer bound -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.TowerBounds
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open GoodAbsolute
open Filter Topology

open Analysis.ActualMargins

variable {G H : Type} [MeasurableSpace G] [MeasurableSpace H]
  {μ : Measure G} {ν : Measure H} [SigmaFinite μ] [SigmaFinite ν]

theorem nested {p : G × H → ℝ} (hm : Measurable p) (hp : ∀ z, 0 ≤ p z)
    (hi : ∀ g, Integrable (fun a ↦ p (g,a)) ν)
    {q : G → ℝ} (hq : Integrable q μ)
    (b : ∀ g, (∫ a, p (g,a) ∂ν) ≤ q g) :
    Integrable p (μ.prod ν) ∧ (∫ z, p z ∂μ.prod ν) ≤ ∫ g, q g ∂μ := by
  have h : Integrable p (μ.prod ν) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall hi,?_⟩
    refine hq.mono' hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable (Eventually.of_forall fun g ↦ ?_)
    simp only [Real.norm_of_nonneg (hp _)]
    rw [Real.norm_of_nonneg (integral_nonneg fun a ↦ hp (g,a))]
    exact b g
  rw [integral_prod _ h]
  exact ⟨h,integral_mono h.integral_prod_left hq b⟩

end BMSZ.Theory.GoodIntegral.TowerBounds
