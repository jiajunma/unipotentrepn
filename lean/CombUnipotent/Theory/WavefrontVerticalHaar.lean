import CombUnipotent.Theory.WavefrontVerticalMeasure

/-! # Normalized compact Haar measure and real radical volume -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel

def compactHaar (C : ClassicalSpace V) : Measure C.compactGroup :=
  Measure.haarMeasure ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

instance : IsProbabilityMeasure (compactHaar C) where
  measure_univ := Measure.haarMeasure_self

instance : (compactHaar C).IsHaarMeasure := by unfold compactHaar; infer_instance

def verticalVolume (C : ClassicalSpace V) (P : Submodule ℂ V) : Measure (Vertical C P) :=
  verticalMeasure (compactHaar C) (Measure.addHaar (G := realRadical C P))

instance : SFinite (verticalVolume C P) := by unfold verticalVolume; infer_instance

theorem volume_haar (C : ClassicalSpace V) (P : Submodule ℂ V) :
    Haar (verticalVolume C P) (radicalDimension C P) :=
  vertical_haar _ _

end BMSZ.Theory.WavefrontRow.Incidence.Germs
