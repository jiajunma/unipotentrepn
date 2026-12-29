import CombUnipotent.Theory.JAMSNativeRealAction
import CombUnipotent.Theory.JAMSUniqueRealDifferential
import CombUnipotent.Theory.JAMSAdaptedTest
import CombUnipotent.Theory.JAMSAdaptedExistence

/-! # The unique enveloping operator in any adapted native coordinates -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory.GoodOscillator BMSZ.Analysis.Polar.Lie
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.Orbit BMSZ.Analysis.OpenCell.Compact
open BMSZ.Theory.InducedUnitary

theorem classical_differential_exists {s : Signature} {b : BasisAt s} (hb : Adapted b) {X : Action
    (standardGroup s).G} (h : SmoothModerate (standardGroup s) (operators X)) :
    ∃! D : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ X.V, Differentiates (classicalMatrix b) X
      D := by
  letI : PolynormableSpace ℂ X.V := h.poly
  obtain ⟨d, hd⟩ := native_real_action (s := s) (X := X) h
  exact unique_differential_of_real (X := X) (m := classicalMatrix b)
    (standardGroup s).native.represent (nativeCoordinates b)
    (native_coordinates_group b) (nativeColumn hb) (fun x ↦ x.val)
    (native_coordinates_velocity hb) (native_column_pair hb)
    (native_column_smul hb) (native_column_lie hb)
    (native_velocity_lift (s := s)) d hd

theorem native_axis_direction (s : Signature) (i :
    BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger.Index (standardGroup s).space) :
    Direction (((standardGroup s).native.paths (standardGroup_cover s).finite).line i) := by
  have a := ((standardGroup s).native.axes (standardGroup_cover s).finite).axis i
  exact ⟨a.cont, a.zero, a.add⟩

end BMSZ.Theory.Paper.JAMS.Family
