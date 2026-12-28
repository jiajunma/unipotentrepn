import CombUnipotent.Theory.WavefrontStabilizerTonelli

/-! # Averaging a nonnegative probe over the middle and radical variables -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

variable (hp : Isotropic C P)
  (μ : Measure (Chart (middle C P))) (ν : Measure (realRadical C P))
  {f : Chart V → ℝ≥0∞}

def planeAverage (f : Chart V → ℝ≥0∞) (k : C.compactGroup) : ℝ≥0∞ :=
  ∫⁻ y, ∫⁻ r, f (planePoint hp k y r) ∂ν ∂μ

theorem planePoint_measurable (k : C.compactGroup) :
    Measurable fun p : Chart (middle C P) × realRadical C P ↦ planePoint hp k p.1 p.2 :=
  measurable_at_plane (F := planePoint hp) (planePoint_continuous hp).measurable k

theorem planePoint_inner [SFinite ν] (hf : Measurable f) (k : C.compactGroup) :
    Measurable fun y ↦ ∫⁻ r, f (planePoint hp k y r) ∂ν :=
  (hf.comp (planePoint_measurable hp k)).lintegral_prod_right'

theorem planeAverage_measurable [SFinite μ] [SFinite ν] (hf : Measurable f) :
    Measurable (planeAverage hp μ ν f) :=
  measurable_plane_averages (F := planePoint hp) (planePoint_continuous hp).measurable hf

theorem planeAverage_shift [ν.IsAddHaarMeasure] (hf : Measurable f)
    (k : C.compactGroup) (m : compactFix C P)
    {y : Chart (middle C P)} (hy : y ∈ realLie hp.adapted.space) :
    (∫⁻ r, f (planePoint hp (k*m.val) y r) ∂ν) =
      ∫⁻ r, f (planePoint hp k (groupConj (stabilizerMiddle hp m) y) r) ∂ν := by
  obtain ⟨t,he⟩ := planePoint_twist hp k m hy
  exact average_linear_shift (F := planePoint hp) (planePoint_continuous hp).measurable hf
    (radicalConj m).continuous.measurable (radicalConj_haar ν m) he

end BMSZ.Theory.WavefrontRow.Incidence.Germs
