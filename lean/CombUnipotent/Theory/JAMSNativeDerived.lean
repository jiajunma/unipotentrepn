import CombUnipotent.Theory.JAMSNativeUnique

/-! # The derived enveloping action on the given classical space -/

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

/-- The differential of the given smooth moderate action in the given
adapted basis. No choice of partition or infinitesimal character enters. -/
def classicalDerived {s : Signature} {b : BasisAt s} (hb : Adapted b)
    {X : Action (standardGroup s).G} (h : SmoothModerate (standardGroup s) (operators X)) :
    (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ X.V :=
  (classical_differential_exists hb (X := X) h).exists.choose

end BMSZ.Theory.Paper.JAMS.Family
