import CombUnipotent.Analysis.NativeRallisDilationTest

/-! # An absolute integral bound under a compact change of variables -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical


open scoped ENNReal
variable {K : Type*} [MeasurableSpace K] {μ : Measure K} [IsFiniteMeasure μ]

theorem push_bound (b : Cutoff.Change μ) {f : K → ℝ} (hf : Measurable f)
    (hp : ∀ x, 0 ≤ f x) {a : ℝ} (hb : ∀ x, b.jac x * f (b.move x) ≤ a) :
    (∫ x, f x ∂μ) ≤ a * μ.real Set.univ := by
  let j := fun x ↦ ENNReal.ofReal (b.jac x)
  have hm : Measurable j := b.measJac.ennreal_ofReal
  have ht : ∀ᵐ x ∂μ, j x < ∞ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have he := integral_map_of_stronglyMeasurable (μ := μ.withDensity j) b.meas
    hf.stronglyMeasurable
  rw [show Measure.map b.move (μ.withDensity j) = μ from b.push,
    integral_withDensity_eq_integral_toReal_smul hm ht] at he
  simp only [j,ENNReal.toReal_ofReal (b.pos _).le,smul_eq_mul] at he
  rw [he,mul_comm a,← smul_eq_mul,← integral_const]
  apply integral_mono_of_nonneg _ (integrable_const a)
  · exact Eventually.of_forall hb
  exact Eventually.of_forall (fun x ↦ mul_nonneg (b.pos x).le (hp _))

end BMSZ.Analysis.StarExact.Dilation
