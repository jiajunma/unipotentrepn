import CombUnipotent.Analysis.OpenCellQuotient

/-!
# Passing to the open-cell measure

The geometric input is an identity of measures, independent of all matrix
coefficients. A density allows different normalizations of the two section
trivializations. The omitted boundary needs only to be null.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory
open scoped NNReal ENNReal

variable {G X Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X]
  [MeasurableSpace Y] {μ : Measure G} {ν : Measure X} {ρ : Measure Y}

/-- Disintegration on the full-measure open orbit, including the section weights. -/
structure Chart (μ : Measure G) (ν : Measure X) (ρ : Measure Y) where
  cell : Set Y
  full : ∀ᵐ y ∂ρ, y ∈ cell
  j : X × G → Y
  w : X × G → ℝ≥0
  w_measurable : Measurable w
  push : MeasurePreserving j ((ν.prod μ).withDensity (fun p ↦ (w p : ℝ≥0∞))) (ρ.restrict cell)
  a : X × G → ℂ
  b : X × G → ℂ
  weight : ∀ p, a p * b p = ((w p : ℝ) : ℂ)

omit [Group G] in
theorem Chart.pull (C : Chart μ ν ρ) {F : Y → ℂ} (hf : Integrable F ρ) :
    Integrable (fun p ↦ C.a p * C.b p * F (C.j p)) (ν.prod μ) ∧
    (∫ y, F y ∂ρ) = ∫ p, C.a p * C.b p * F (C.j p) ∂ν.prod μ := by
  have h := C.push
  rw [Measure.restrict_eq_self_of_ae_mem C.full] at h
  have hm := hf.aestronglyMeasurable
  rw [← h.map_eq] at hm
  have hi := (integrable_withDensity_iff_integrable_smul C.w_measurable).mp
    (h.integrable_comp_of_integrable hf)
  simp only [C.weight,← Complex.real_smul,← NNReal.smul_def]
  refine ⟨hi,?_⟩
  exact (congrArg (fun m ↦ ∫ y, F y ∂m) h.map_eq.symm).trans
    ((integral_map h.measurable.aemeasurable hm).trans
      (integral_withDensity_eq_integral_smul C.w_measurable (F ∘ C.j)))

variable [SFinite μ] [SFinite ν] {χ : G →* ℂ} {f f' : G → X → ℂ}

/-- Apply the two transformation laws separately. This supplies the section
pairing in the weak and Bochner forms of the change of variables. -/
theorem Chart.sections (C : Chart μ ν ρ) {F : G → Y → ℂ} {F' : Y → ℂ}
    (h : ∀ g, Integrable (fun y ↦ F g y * F' y) ρ)
    (hl : ∀ g x h, C.a (x,h) * F g (C.j (x,h)) = χ g * f (g⁻¹ * h) x)
    (hr : ∀ x h, C.b (x,h) * F' (C.j (x,h)) = f' h x) (g : G) :
    Integrable (fun p : X × G ↦ χ g * f (g⁻¹ * p.2) p.1 * f' p.2 p.1) (ν.prod μ) ∧
    (∫ y, F g y * F' y ∂ρ) = sectionPair χ f f' μ ν g := by
  obtain ⟨hi,he⟩ := C.pull (h g)
  have hz : (fun p ↦ C.a p * C.b p * (F g (C.j p) * F' (C.j p))) =
      fun p ↦ χ g * f (g⁻¹ * p.2) p.1 * f' p.2 p.1 := by
    funext p
    rcases p with ⟨x,h⟩
    rw [mul_mul_mul_comm,hl,hr]
  rw [hz] at hi he
  exact ⟨hi,he.trans (integral_prod _ hi)⟩

theorem Chart.compact_sections [TopologicalSpace Y] [OpensMeasurableSpace Y]
    [CompactSpace Y] [IsFiniteMeasureOnCompacts ρ]
    (C : Chart μ ν ρ) {F : G → Y → ℂ} {F' : Y → ℂ}
    (hc : ∀ g, Continuous (F g)) (hc' : Continuous F')
    (hl : ∀ g x h, C.a (x,h) * F g (C.j (x,h)) = χ g * f (g⁻¹ * h) x)
    (hr : ∀ x h, C.b (x,h) * F' (C.j (x,h)) = f' h x) :
    ∀ᵐ g ∂μ, (∫ y, F g y * F' y ∂ρ) = sectionPair χ f f' μ ν g :=
  Filter.Eventually.of_forall fun g ↦
    (C.sections (fun a ↦ ((hc a).mul hc').integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hl hr g).2

end BMSZ.Analysis.OpenCell
