import CombUnipotent.Theory.JAMSNativeDerivedLaws

/-! # The original length witness on the derived classical action -/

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

theorem classical_differential_length {s : Signature} {X : Action (standardGroup s).G} (h :
    CasselmanWallach (standardGroup_cover s) (operators X)) :
    ∃ (b : BasisAt s) (hb : Adapted b) (D : BMSZ.Analysis.SectionTen.Moment.Differential
      ((standardGroup s).native.paths (standardGroup_cover s).finite) (operators X)),
      BMSZ.Analysis.SectionTen.HarishChandra.FiniteLength (π := operators X) (standardGroup
      s).native.K.subtype D ∧ Differentiates (classicalMatrix b) X (classicalDerived hb (X := X)
      h.toSmoothModerate) ∧ ∀ i, ∃ x : (family s.kind).Lie s.dim, x.val = nativeCoordinates b
      (BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension.directions i) ∧ D.atLine i =
      (classicalDerived hb (X := X) h.toSmoothModerate) (ι ℂ x) := by
  obtain ⟨b, hb⟩ := adapted_exists s
  obtain ⟨D, hD⟩ := h.length
  refine ⟨b, hb, D, hD, ?_, ?_⟩
  · exact classical_derived_test hb (X := X) h.toSmoothModerate
  · exact classical_derived_axes hb (X := X) h.toSmoothModerate D

end BMSZ.Theory.Paper.JAMS.Family
