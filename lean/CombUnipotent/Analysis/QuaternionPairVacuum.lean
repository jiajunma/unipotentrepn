import CombUnipotent.Analysis.QuaternionPairContinuous
import CombUnipotent.Analysis.QuaternionFramesVacuum

/-! # Exact Cartan coefficients of the quaternionic plane pair -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real Heisenberg
open QuaternionAxes (axis axis_surj change switch switch_sym switch_unitary)
open QuaternionFrames (weights)

open QuaternionFrames (incl Compact)

theorem pairLift_fixed (k : Compact) :
    (pairLift (incl k)).op (Vacuum.vector 8) = Vacuum.vector 8 := by
  rw [pairLift_op]
  change op k.1.val ((rightLift k.2.val).op _) = _
  rw [right_fixed,op_compact]

theorem pairLift_axis (t r : ℝ) :
    (pairLift (QuaternionFrames.radial t r)).sym = Heisenberg.diagonal (weights t r) := by
  ext1 x
  obtain ⟨q,p,z,rfl⟩ := axis_surj x
  rw [pairLift_sym]
  unfold QuaternionFrames.radial
  change sym (a .symplectic t) ((rightLift (a .orthogonal r)).sym (axis q p z)) = _
  rw [right_diagonal,QuaternionFrames.signed_axis,sym_a,QuaternionFrames.signed_axis]
  simp only [neg_add,neg_neg,smul_smul,exp_add,zero_add,neg_zero]

theorem pair_vacuum (g : Sp × Ostar) :
    pairOsc.vacuum g = ((RankOne.kernel (sp.radial g.1) (orth.radial g.2))^4 : ℝ) :=
  QuaternionFrames.kernel pairOsc pairLift_fixed axis_scale g

theorem pair_positive (g : Sp × Ostar) : 0 < (pairOsc.vacuum g).re :=
  QuaternionFrames.positive pairOsc pairLift_fixed axis_scale g

end BMSZ.Analysis.Principal.Model.QMat
