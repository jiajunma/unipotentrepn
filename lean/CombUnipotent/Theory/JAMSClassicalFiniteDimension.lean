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

theorem native_zero_finite {s : Signature} {b : BasisAt s} (hb : Adapted b) {X : Action
    (standardGroup s).G} (h : SmoothModerate (standardGroup s) (operators X)) (hz : ∀ x : (family
    s.kind).Lie s.dim, classicalDerived hb (X := X) h (ι ℂ x) = 0) (hs : X.Simple) :
    FiniteDimensional ℂ X.V := by
  letI : PolynormableSpace ℂ X.V := h.poly
  letI : FirstCountableTopology X.V := h.count
  haveI : CompactSpace (standardGroup s).native.K := (standardGroup s).native.compact
  haveI : SecondCountableTopology (standardGroup s).native.K :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact finite_of_compact_operators X (standardGroup s).native.K.subtype hs h.complete
    (fun v ↦ (h.strong v).comp continuous_subtypeVal)
    (native_zero_compact_image hb (X := X) h hz)

end BMSZ.Theory.Paper.JAMS.Family
