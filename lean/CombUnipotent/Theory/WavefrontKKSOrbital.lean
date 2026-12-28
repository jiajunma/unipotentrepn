import CombUnipotent.Theory.WavefrontKKSUnique

/-! # Orbital measures with only ambient compact finiteness as input -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

def kirillovOrbital (C : ClassicalSpace V) (zs : DualPart)
    (h : ∀ z : RealClasses C zs, IsFiniteMeasureOnCompacts (kirillovMeasure z)) :
    Orbital C zs where
  μ := kirillovMeasure
  localFinite := h
  concentrated := kirillov_concentrated
  positive := kirillov_positive

theorem kirillov_coordinates (C : ClassicalSpace V) (zs : DualPart)
    (h : ∀ z : RealClasses C zs, IsFiniteMeasureOnCompacts (kirillovMeasure z)) :
    OrbitalCoordinates (kirillovOrbital C zs h) :=
  OrbitalCoordinates.of_liouville kirillov_law

theorem OrbitalCoordinates.canonical {D : Orbital C zs} (hD : OrbitalCoordinates D)
    (z : RealClasses C zs) : D.μ z = kirillovMeasure z :=
  kirillov_unique z (hD.integration z) (D.concentrated z)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
