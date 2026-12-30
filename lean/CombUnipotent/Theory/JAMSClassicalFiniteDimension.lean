import CombUnipotent.Theory.JAMSCompactDimension
import CombUnipotent.Theory.JAMSNativeZeroUnitary
import CombUnipotent.Theory.JAMSClassicalCompact

/-! # Classical actions at rank zero and with zero differential -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory BMSZ.Theory.InducedUnitary BMSZ.Orbit
open BMSZ.Analysis.OpenCell.Compact BMSZ.Theory.UnitaryLift

theorem compact_classical_finite (s : Signature) (hr : s.rank = 0) (xs : DualPart) (X : Action
    (standardGroup s).G) (h : SpecialClassical s xs X) :
    FiniteDimensional ℂ X.V := by
  rcases h with ⟨_, _, hc, hs, _⟩
  letI : PolynormableSpace ℂ X.V := hc.poly
  letI : FirstCountableTopology X.V := hc.count
  haveI : CompactSpace (standardGroup s).G := rank_zero_compact s hr
  exact finite_of_compact_group X hs hc.complete (fun v ↦ hc.strong v)

end BMSZ.Theory.Paper.JAMS.Family
