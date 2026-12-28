import CombUnipotent.Theory.GoodIntegralInducedWeak
import CombUnipotent.Theory.GoodOscillatorAction
import CombUnipotent.Theory.WavefrontFamilySelector

/-! # The smooth representation on the original section space -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.OpenCell.Compact ClassicalGroup
open GoodOscillator WavefrontRow
open scoped Classical

namespace Induced

variable {S : Stage} (a : ModelAt S) (Y : Sections S.toClassicalGroup)
  (w : WeakAction (S := S.toClassicalGroup) Y.τ)

def smooth : InductionStep.Smooth S := by
  have := Moment.separating (X := Y.X)
  exact {
    E := Y.X
    π := Y.τ
    strong := w.orbit
    d := a.action w
    compat := a.compatible w S.add }

theorem complete (Y : Sections S.toClassicalGroup) :
    @CompleteSpace Y.X (IsTopologicalAddGroup.rightUniformSpace _) := by
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  exact Y.comp

end Induced
end BMSZ.Theory.GoodIntegral
