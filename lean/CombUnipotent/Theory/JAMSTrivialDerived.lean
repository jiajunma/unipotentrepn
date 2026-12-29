import CombUnipotent.Theory.JAMSTrivialPaths

/-! # The canonical derivative on a representation trivial along every one-parameter subgroup -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Orbit
open BMSZ.Analysis.OpenCell.Compact
open BMSZ.Counting.Continuation.AV

theorem native_trivial_derived {s : Signature} {b : BasisAt s} (hb : Adapted b) {X : Action
    (standardGroup s).G} (h : SmoothModerate (standardGroup s) (operators X)) (ht : ∀ c : ℝ →
    (standardGroup s).G, Direction c → ∀ t : ℝ, X.act (c t) = 1) :
    classicalDerived hb (X := X) h = (Algebra.ofId ℂ (Module.End ℂ X.V)).comp (matrixData
      (family s.kind) s.dim).augmentation := by exact (classical_derived_unique hb (X := X) h (augmentation_differentiates hb (X := X) h ht)).symm

theorem native_trivial_zero {s : Signature} {b : BasisAt s} (hb : Adapted b) {X : Action
    (standardGroup s).G} (h : SmoothModerate (standardGroup s) (operators X)) (ht : ∀ c : ℝ →
    (standardGroup s).G, Direction c → ∀ t : ℝ, X.act (c t) = 1) :
    ∀ x : (family s.kind).Lie s.dim, classicalDerived hb (X := X) h (ι ℂ x) = 0 := by
  intro x
  have ha := classical_derived_unique hb (X := X) h (augmentation_differentiates hb (X := X) h ht)
  have he : (matrixData (family s.kind) s.dim).augmentation (ι ℂ x) = 0 :=
    (matrixData (family s.kind) s.dim).augment_gen x
  rw [← ha]
  exact (congrArg (Algebra.ofId ℂ (Module.End ℂ X.V)) he).trans
    (map_zero (Algebra.ofId ℂ (Module.End ℂ X.V)))

end BMSZ.Theory.Paper.JAMS.Family
