import CombUnipotent.Theory.JAMSNativeCompactImage

/-! # A definite invariant form from the zero differential in a single basis -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Orbit
open BMSZ.Analysis.OpenCell.Compact BMSZ.Theory.UnitaryLift

theorem native_zero_unitary {s : Signature} {b : BasisAt s} (hb : Adapted b) {X : Action
    (standardGroup s).G} (h : SmoothModerate (standardGroup s) (operators X)) (hz : ∀ x : (family
    s.kind).Lie s.dim, classicalDerived hb (X := X) h (ι ℂ x) = 0) (hs : X.Simple) :
    Unitarizable X := by
  letI : PolynormableSpace ℂ X.V := h.poly
  letI : FirstCountableTopology X.V := h.count
  haveI : CompactSpace (standardGroup s).native.K := (standardGroup s).native.compact
  exact CompactRow.compact_image_unitary X (standardGroup s).native.K.subtype hs h.complete
    (fun v ↦ (h.strong v).comp continuous_subtypeVal)
    (native_zero_compact_image hb (X := X) h hz)

end BMSZ.Theory.Paper.JAMS.Family
