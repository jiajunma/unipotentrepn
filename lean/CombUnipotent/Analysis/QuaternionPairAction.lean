import CombUnipotent.Analysis.QuaternionAxesTurn
import CombUnipotent.Analysis.QuaternionFramesWeights
import CombUnipotent.Analysis.PrincipalWittVacuum
import CombUnipotent.Analysis.HeisenbergTransport

/-! # Two genuine lifts in the same Schrödinger model -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real Heisenberg
open QuaternionAxes (axis axis_surj change switch switch_sym switch_unitary)
open QuaternionFrames (weights)

theorem sym_mul {s : Form} (g h : Iso s) (x : Point 8) :
    sym (g*h) x = sym g (sym h x) := by
  obtain ⟨q,p,z,rfl⟩ := axis_surj x
  have hc : contragredient (g*h) = contragredient g * contragredient h := by
    simp [contragredient,mul_assoc]
  rw [sym_axis,sym_axis,sym_axis,momentum,momentum,momentum,hc,act_mul,act_mul]

def rightLift (h : Ostar) := switch.transport (lift h)

theorem right_sym (h : Ostar) (x : Point 8) :
    (rightLift h).sym x = change.symm (sym h (change x)) := by
  rw [rightLift,Implementer.transport_sym,switch_sym]
  rfl

theorem right_op (h : Ostar) (u : Model 8) :
    (rightLift h).op u = switch.op.symm (op h (switch.op u)) := rfl

theorem right_mul (g h : Ostar) (u : Model 8) :
    (rightLift (g*h)).op u = (rightLift g).op ((rightLift h).op u) := by
  have hm : ∀ v, op (g*h) v = op g (op h v) := (osc _).mul g h
  rw [right_op,hm,right_op,right_op,ContinuousLinearEquiv.apply_symm_apply]

theorem right_one (u : Model 8) : (rightLift 1).op u = u := by
  have h : ∀ v, op (1 : Ostar) v = v := (osc _).one
  rw [right_op,h,ContinuousLinearEquiv.symm_apply_apply]

theorem right_fixed (k : K .orthogonal) :
    (rightLift (k : Ostar)).op (Vacuum.vector 8) = Vacuum.vector 8 :=
  switch.transport_fixed (lift k.val) switch_unitary (op_compact k)

theorem op_vacuum {s : Form} (g : Iso s) :
    pairing ((lift g).op (Vacuum.vector 8)) (Vacuum.vector 8) =
      (exp (-4 * log (cosh ((matrices s).plane.radial g))) : ℝ) :=
  ((osc s).vacuum_eq g).symm.trans (vacuum_radial g)

theorem right_vacuum (h : Ostar) :
    pairing ((rightLift h).op (Vacuum.vector 8)) (Vacuum.vector 8) =
      (exp (-4 * log (cosh (orth.radial h))) : ℝ) :=
  (switch.transport_vacuum (lift h) switch_unitary).trans (op_vacuum h)

theorem pair_sym_commute (g : Sp) (h : Ostar) (x : Point 8) :
    (lift g).sym ((rightLift h).sym x) = (rightLift h).sym ((lift g).sym x) := by
  rw [right_sym,right_sym]
  exact sym_commute g h x

theorem left_compact_commute (k : K .symplectic) (h : Ostar) (u : Model 8) :
    op (k : Sp) ((rightLift h).op u) = (rightLift h).op (op (k : Sp) u) := by
  have hn : pairing ((rightLift h).op (Vacuum.vector 8)) (Vacuum.vector 8) ≠ 0 := by
    rw [right_vacuum]
    exact Complex.ofReal_ne_zero.mpr (exp_ne_zero _)
  exact ((rightLift h).commute_of_fixed (lift k.val) (op_compact k) hn
    (fun x ↦ (pair_sym_commute k.val h x).symm) u).symm

theorem right_compact_commute (g : Sp) (k : K .orthogonal) (u : Model 8) :
    op g ((rightLift (k : Ostar)).op u) = (rightLift (k : Ostar)).op (op g u) := by
  have hn : pairing ((lift g).op (Vacuum.vector 8)) (Vacuum.vector 8) ≠ 0 := by
    rw [op_vacuum]
    exact Complex.ofReal_ne_zero.mpr (exp_ne_zero _)
  exact (lift g).commute_of_fixed (rightLift k.val) (right_fixed k) hn
    (pair_sym_commute g k.val) u

end BMSZ.Analysis.Principal.Model.QMat
