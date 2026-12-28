import CombUnipotent.Theory.WavefrontFourierFormula

/-! # The complete linear Fourier data of a parabolic descent -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel

variable (hp : Isotropic C P)

def Fourier.actual (κ : Measure C.compactGroup) [IsFiniteMeasure κ]
    (η : Measure (realBlocks hp)) [η.IsAddHaarMeasure]
    (ν : Measure (realRadical C P)) [ν.IsAddHaarMeasure] :
    Fourier hp (verticalMeasure κ ν) :=
  let e := radical_frequency C P
  Fourier.of_slice (normalizedHaar hp η ν e.choose) η
    (normalized_slice hp κ η ν e.choose e.choose_spec)

def Fourier.canonical : Fourier hp (verticalVolume C P) :=
  Fourier.actual hp (compactHaar C) (Measure.addHaar (G := realBlocks hp))
    (Measure.addHaar (G := realRadical C P))

end BMSZ.Theory.WavefrontRow.Incidence.Germs
