import CombUnipotent.Theory.WavefrontStabilizerMarked
import CombUnipotent.Theory.WavefrontStabilizerDescent

/-! # The restricted incidence integral as a compact quotient integral -/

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

theorem planeAverage_integral (dk : Measure C.compactGroup) [IsFiniteMeasure dk]
    [SFinite μ] [ν.IsAddHaarMeasure] (hf : Measurable f)
    {A : Set (Submodule ℂ V)} (ha : IsOpen A) :
    (∫⁻ p in {p : Domain C P | mark p ∈ A}, f (base hp p) ∂μ.prod (verticalMeasure dk ν)) =
      ∫⁻ k in {k : C.compactGroup | P.map k.val.toLinearMap ∈ A},
        planeAverage hp μ ν f k ∂dk := by
  have h := marked_tonelli (μ := μ) (ν := ν) (dk := dk) (productVariables C P)
    (S := {k : C.compactGroup | P.map k.val.toLinearMap ∈ A})
    (ha.preimage (compact_flag_continuous C P)).measurableSet
    (mark_measurable ha) (fun _ _ _ ↦ Iff.rfl) (hf.comp (base_measurable hp))
  simpa only [verticalMeasure,planeAverage,planePoint_eq,Function.comp_def] using h

end BMSZ.Theory.WavefrontRow.Incidence.Germs
