import CombUnipotent.Theory.JAMSNativePolarPath

/-! # The image of the original action when its differential is zero -/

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

theorem native_zero_compact_image {s : Signature} {b : BasisAt s} (hb : Adapted b) {X : Action
    (standardGroup s).G} (h : SmoothModerate (standardGroup s) (operators X)) (hz : ∀ x : (family
    s.kind).Lie s.dim, classicalDerived hb (X := X) h (ι ℂ x) = 0) :
    ∀ g : (standardGroup s).G, ∃ k : (standardGroup s).native.K, X.act g = X.act ((standardGroup
      s).native.K.subtype k) := by
  intro g
  obtain ⟨k, c, hc, hg⟩ :=
    native_polar_direction (standardGroup s) (standardGroup_cover s) g
  refine ⟨k, ?_⟩
  rewrite [hg, map_mul, native_zero_direction hb (X := X) h hz c hc 1, mul_one]
  rfl

end BMSZ.Theory.Paper.JAMS.Family
