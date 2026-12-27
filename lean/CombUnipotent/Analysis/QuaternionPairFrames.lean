import CombUnipotent.Analysis.QuaternionPairBalanced
import CombUnipotent.Analysis.QuaternionFramesUndo

/-! # Cartan charts for the two plane groups without a choice of lift -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real Heisenberg
open QuaternionAxes (axis axis_surj change switch switch_sym switch_unitary)
open QuaternionFrames (weights)

open QuaternionFrames (Compact incl)

theorem pairLift_compact (k : Compact) : (pairLift (incl k)).UnitaryFrame :=
  ((switch_unitary.trans (lift_compact_frame k.2)).trans switch_unitary.undo).trans
    (lift_compact_frame k.1)

def pairFrames : Frames (J := Compact × Bool) pairOsc :=
  QuaternionFrames.strong_frames pairOsc QuaternionAxes.turn QuaternionAxes.turn_axis
    QuaternionAxes.turn_unitary pairLift_mul pairLift_compact pairLift_axis

end BMSZ.Analysis.Principal.Model.QMat
