import CombUnipotent.Theory.GoodIntegralInducedStage

/-! # One matrix-support problem on each actual normalized section action -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.OpenCell.Compact ClassicalGroup
open GoodOscillator WavefrontRow
open scoped Classical

namespace Induced
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS

variable {A : Stage} {U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams A.toClassicalGroup U R s xs q i)
  (u : Z.family.Coordinates k)

variable (C : Coordinates (Z.phase i).target) (Y : Sections U)
  (w : WeakAction (S := U) Y.τ)

/-- Both the underlying flag and the continuous action are fixed before
the use of the associated-variety theorem. -/
def actual : InductionFrame (stage Z u C Y w) :=
  frame (model Z u C Y w) Y w u.split.flag (flag u)
    (DualPart.momentDescent xs (q.1+q.2))
    (Center.point (linear s (finrank ℂ u.split.flag)))
    (Center.point (Neutral.values A.rows))

def label : FrameLabel := ⟨_,actual Z u C Y w⟩

theorem realizes : FrameOn (onlyFrame (label Z u C Y w))
    u.split.flag (DualPart.momentDescent xs (q.1+q.2)) Y :=
  id_realizes (model Z u C Y w) Y w _ (flag u) _ _ _

theorem central :
    (stage Z u C Y w).center.eval ((actual Z u C Y w).νb ++ (actual Z u C Y w).νg) =
      C.center.character (targetRows Z u) :=
  joined_center C.center _ _ _

theorem support_iff :
    (actual Z u C Y w).SupportInduction ↔ MatrixSupport Z u Y.τ := Iff.rfl

end Induced
end BMSZ.Theory.GoodIntegral
