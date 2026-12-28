import CombUnipotent.Theory.GoodIntegralInducedSmooth

/-! # An induction frame on the very space of sections -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.OpenCell.Compact ClassicalGroup
open GoodOscillator WavefrontRow
open scoped Classical

namespace Induced

open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
variable {S : Stage} (a : ModelAt S) (Y : Sections S.toClassicalGroup)
  (w : WeakAction (S := S.toClassicalGroup) Y.τ)
  (P : Submodule ℂ S.V) (e : Isotropic S.space P) (ys : DualPart)
  (νb νg : List ℂ)

def frame : InductionFrame S where
  tests := GoodOscillator.orbitFrame a
  X := smooth a Y w
  P := P
  iso := e
  linear := [finrank ℂ P]
  smaller := ys
  νb := νb
  νg := νg

theorem id_realizes :
    FrameOn (onlyFrame ⟨S,frame a Y w P e ys νb νg⟩) P ys Y :=
  .frame (frame a Y w P e ys νb νg) rfl rfl (complete Y) Y
    (ContinuousLinearMap.id ℂ Y.X) Function.surjective_id (fun _ _ ↦ rfl)

end Induced
end BMSZ.Theory.GoodIntegral
