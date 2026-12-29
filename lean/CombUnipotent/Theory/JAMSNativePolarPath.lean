import CombUnipotent.Theory.JAMSNativeDerivedLaws
import CombUnipotent.Theory.JAMSZeroDirection
import CombUnipotent.Theory.JAMSClassicalCompact
import CombUnipotent.Analysis.IntegralFockHalfAxis

/-! # A lifted polar decomposition and the zero action on its real line -/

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

theorem native_polar_direction (S : ClassicalGroup) (h : S.CoverData) (g : S.G) :
    ∃ (k : S.native.K) (c : ℝ → S.G), Direction c ∧ g = (k : S.G) * c 1 := by
  obtain ⟨k, c, ⟨a⟩, hg⟩ := S.native.polar_axis h.finite g
  exact ⟨⟨k.val, k.property⟩, c, ⟨a.cont, a.zero, a.add⟩, hg⟩

theorem native_zero_direction {s : Signature} {b : BasisAt s} (hb : Adapted b) {X : Action
    (standardGroup s).G} (h : SmoothModerate (standardGroup s) (operators X)) (hz : ∀ x : (family
    s.kind).Lie s.dim, classicalDerived hb (X := X) h (ι ℂ x) = 0) (c : ℝ → (standardGroup s).G)
    (hc : Direction c) (t : ℝ) :
    X.act (c t) = 1 := by
  letI : PolynormableSpace ℂ X.V := h.poly
  letI : SeparatingDual ℂ X.V := BMSZ.Analysis.SectionTen.Moment.separating
  exact zero_on_direction (X := X) (classical_derived_test hb (X := X) h) hz c hc t

end BMSZ.Theory.Paper.JAMS.Family
