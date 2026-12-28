import CombUnipotent.Theory.WavefrontKKSRegular

/-! # The measure of an injective weighted parametrization -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] {z : RealClasses C zs}
    {S : Set E} {φ : E → Chart V} {w : E → ℝ} {q : Chart V → ℝ≥0∞}

def paramMeasure (b : Basis ι ℝ E) (φ : E → Chart V) (w : E → ℝ) (S : Set E) :
    Measure (Chart V) :=
  ((b.addHaar.restrict S).withDensity (fun x ↦ ENNReal.ofReal (w x))).map φ

omit [FiniteDimensional ℂ V] in
theorem param_integral (b : Basis ι ℝ E) (hφ : Measurable φ) (hw : Measurable w)
    (S : Set E) (hq : Measurable q) :
    (∫⁻ t, q t ∂paramMeasure b φ w S) =
      ∫⁻ x in S, q (φ x) * ENNReal.ofReal (w x) ∂b.addHaar := by
  rw [paramMeasure,lintegral_map hq hφ,
    lintegral_withDensity_eq_lintegral_mul _ hw.ennreal_ofReal (g := fun x ↦ q (φ x))
      (hq.comp hφ)]
  apply lintegral_congr
  intro x
  exact mul_comm _ _

omit [FiniteDimensional ℂ V] in
theorem param_restrict (b : Basis ι ℝ E) (hφ : Measurable φ) (hw : Measurable w)
    (S : Set E) {A : Set (Chart V)} (ha : MeasurableSet A) (hq : Measurable q) :
    (∫⁻ t in A, q t ∂paramMeasure b φ w S) =
      ∫⁻ x in S ∩ φ ⁻¹' A, q (φ x) * ENNReal.ofReal (w x) ∂b.addHaar := by
  rw [← lintegral_indicator ha,param_integral b hφ hw S (hq.indicator ha),
    Set.inter_comm S,← Measure.restrict_restrict (hφ ha),← lintegral_indicator (hφ ha)]
  apply lintegral_congr
  intro x
  by_cases h : φ x ∈ A <;> simp [h,Set.indicator]

omit [FiniteDimensional ℂ V] in
theorem param_ae (b : Basis ι ℝ E) (hφ : Measurable φ) (w : E → ℝ)
    (hs : MeasurableSet S) {A : Set (Chart V)} (ha : MeasurableSet A)
    (hm : Set.MapsTo φ S A) : ∀ᵐ t ∂paramMeasure b φ w S, t ∈ A := by
  apply (ae_map_iff hφ.aemeasurable ha).mpr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact (ae_restrict_mem hs).mono fun _ hx ↦ hm hx

def KKSChart.measure (p : KKSChart z) : Measure (Chart V) :=
  paramMeasure (modelBasis p.dim) p.coord p.weight p.domain

end BMSZ.Theory.WavefrontRow.Incidence.Germs
