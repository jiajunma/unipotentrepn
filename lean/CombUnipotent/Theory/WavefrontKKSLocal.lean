import CombUnipotent.Theory.WavefrontKKSOverlap

/-! # Support and compatibility of the exponential chart measures -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {z : RealClasses C zs} (p : KKSChart z)

theorem stratum_borel (z : RealClasses C zs) : MeasurableSet (stratum z) := by
  obtain ⟨B,F,hB,hF,e⟩ := stratum_locally_closed z
  rw [e]
  exact hB.measurableSet.inter hF.measurableSet

theorem KKSChart.concentrated : ∀ᵐ t ∂p.measure, t ∈ stratum z :=
  param_ae _ p.measurable _ p.open_domain.measurableSet (stratum_borel z) p.image

theorem KKSChart.overlap_target (r : KKSChart z) :
    p.measure.restrict r.target = r.measure.restrict p.target := by
  have e := p.overlap _ r.open_domain r.measurable r.injective r.image r.measurable_weight
    r.density
  rw [r.image_eq,← Measure.restrict_restrict r.open_target.measurableSet,
    Measure.restrict_eq_self_of_ae_mem p.concentrated] at e
  exact e

end BMSZ.Theory.WavefrontRow.Incidence.Germs
