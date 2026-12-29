import CombUnipotent.Theory.JAMSNativeDerivedLaws
import CombUnipotent.Theory.JAMSMatrixFlag
import CombUnipotent.Annihilator.FaithfulGenerator

/-! # The augmentation differentiates every action trivial on one-parameter subgroups -/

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

theorem augmentation_differentiates {s : Signature} {b : BasisAt s} (hb : Adapted b) {X : Action
    (standardGroup s).G} (h : SmoothModerate (standardGroup s) (operators X)) (ht : ∀ c : ℝ →
    (standardGroup s).G, Direction c → ∀ t : ℝ, X.act (c t) = 1) :
    Differentiates (classicalMatrix b) X ((Algebra.ofId ℂ (Module.End ℂ X.V)).comp (matrixData
      (family s.kind) s.dim).augmentation) := by
  intro c hc
  obtain ⟨x, hx, _⟩ := classical_derived_test hb (X := X) h c hc
  refine ⟨x, hx, ?_⟩
  intro v L
  have he : (matrixData (family s.kind) s.dim).augmentation (ι ℂ x) = 0 :=
    (matrixData (family s.kind) s.dim).augment_gen x
  simp only [ht c hc]
  change HasDerivAt (fun _ : ℝ ↦ L v)
    (L (((Algebra.ofId ℂ (Module.End ℂ X.V))
      ((matrixData (family s.kind) s.dim).augmentation (ι ℂ x))) v)) 0
  rw [he, map_zero, LinearMap.zero_apply, map_zero]
  exact hasDerivAt_const _ _

end BMSZ.Theory.Paper.JAMS.Family
