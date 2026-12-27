import CombUnipotent.Analysis.OpenCellCompactTestsOn

/-! # The scalar density change on the large flag quotient -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
variable {X K G Ω F V : Type*} [TopologicalSpace K] [MeasurableSpace K]
  [CompactSpace K] [OpensMeasurableSpace K] {dk : Measure K} [IsFiniteMeasure dk]
  [MeasurableSpace X] [MeasurableSpace G] [MeasurableSpace Ω]
  {ν : Measure X} {μ : Measure G} [IsFiniteMeasure ν] [SigmaFinite μ]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {l : F →L[ℂ] C(K,ℂ)} {r : V →L[ℂ] C(K,ℂ)}

/-- The common quotient of compact representatives and open-orbit
parameters. The Radon--Nikodym factor depends on neither section. -/
structure DensityChart (Ω : Type*) [MeasurableSpace Ω]
    (dk : Measure K) (ν : Measure X) (μ : Measure G)
    (l : F →L[ℂ] C(K,ℂ)) (r : V →L[ℂ] C(K,ℂ))
    (f : F → X × G → ℂ) (v : V → X × G → ℂ) where
  closed : K → Ω
  cell : X × G → Ω
  weight : X × G → ℝ≥0
  left : Measurable closed
  right : Measurable cell
  measurable : Measurable weight
  change : dk.map closed =
    ((ν.prod μ).withDensity (fun z ↦ (weight z : ℝ≥0∞))).map cell
  density : F → V → Ω → ℂ
  density_meas : ∀ x y, Measurable (density x y)
  compact : ∀ x y k, density x y (closed k) = l x k * r y k
  open_cell : ∀ x y z, weight z • density x y (cell z) = f x z * v y z

variable {f : F → X × G → ℂ} {v : V → X × G → ℂ}

theorem DensityChart.integral (C : DensityChart Ω dk ν μ l r f v) (x y) :
    (∫ k, l x k * r y k ∂dk) = ∫ t, ∫ g, f x (t,g) * v y (t,g) ∂μ ∂ν := by
  let d := C.density x y
  have hd : StronglyMeasurable d := (C.density_meas _ _).stronglyMeasurable
  have hi : Integrable d (dk.map C.closed) := by
    rw [integrable_map_measure hd.aestronglyMeasurable C.left.aemeasurable]
    simp only [Function.comp_def,d,C.compact]
    exact ((l x).continuous.mul (r y).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [C.change,integrable_map_measure hd.aestronglyMeasurable C.right.aemeasurable] at hi
  have he (z) : C.weight z • d (C.cell z) = f x z * v y z := C.open_cell x y z
  have hs := (integrable_withDensity_iff_integrable_smul C.measurable).mp hi
  change Integrable (fun z ↦ C.weight z • d (C.cell z)) _ at hs
  simp_rw [he] at hs
  rw [← integral_prod _ hs]
  simp_rw [← C.compact]
  change (∫ k, d (C.closed k) ∂dk) = _
  rw [← integral_map C.left.aemeasurable hd.aestronglyMeasurable,C.change,
    integral_map C.right.aemeasurable hd.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul C.measurable]
  simp only [he]
end Compact
end BMSZ.Analysis.OpenCell
